import SqrtDiffusion.Simulation.PhysicalTimeNestedGaussian
import SqrtDiffusion.Simulation.PhysicalTimeWeightBounds
import SqrtDiffusion.Simulation.AdaptedGaussianMoments

/-!
# Bounded physical-time Gaussian recurrence

This additive bridge concerns the frozen manuscript's Gaussian moment/centering
step (eq:parametrix-moment, line 2685), not the parametrix estimator identity or
SDE accuracy. All drift boundedness and measurability assumptions are explicit.
The reference guide only needs measurability for these finite Gaussian statements.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Uniform physical-time moment multiplier on an outer horizon `H`. -/
def momentFactor (eta H beta p : ℝ) : ℝ :=
  Real.sqrt (2 * H / eta) * beta * Real.sqrt (p - 1)

lemma momentFactor_nonneg {eta H beta p : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ momentFactor eta H beta p := by
  unfold momentFactor
  positivity

/-- The zero-gap extension of the source scale is zero, so repeated times are harmless. -/
@[simp] lemma weightScale_self (eta alpha t : ℝ) : weightScale eta alpha t t = 0 := by
  simp [weightScale]

lemma weightScale_le_horizon {eta alpha t u H : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (ht : 0 ≤ t) (hut : u ≤ t) (htH : t ≤ H) :
    weightScale eta alpha t u ≤ Real.sqrt (2 * H / eta) := by
  rcases eq_or_lt_of_le hut with h | h
  · subst u
    simp
  · exact (weightScale_le_sqrt heta halpha ht h).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) heta.le))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

/-- Physical coefficient recurrence. The history factor need not be independent
of the left endpoint; the fresh outer Gaussian alone is independent of history. -/
theorem physicalGaussianStep_memLp_bound
    (p beta C : ℝ) (hp : 2 ≤ p) (hbeta : 0 ≤ beta) (hC : 0 ≤ C)
    {eta alpha t u H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (ht : 0 ≤ t) (hut : u ≤ t) (htH : t ≤ H)
    (w : Ω → ℝ) (query : Ω → E d) (hw : Measurable w) (hq : Measurable query)
    (hqb : ∀ a, ‖query a‖ ≤ beta)
    (hwlp : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    MemLp (fun z => weightScale eta alpha t u * ⟪query z.1, z.2⟫ * w z.1)
      (ENNReal.ofReal p) (μ.prod (stdGaussian (E d))) ∧
    eLpNorm (fun z => weightScale eta alpha t u * ⟪query z.1, z.2⟫ * w z.1)
      (ENNReal.ofReal p) (μ.prod (stdGaussian (E d))) ≤
      ENNReal.ofReal (C * momentFactor eta H beta p) := by
  let B := Real.sqrt 2 * Real.sqrt (2 * H / eta) * beta
  let q : Ω → E d := fun a => (Real.sqrt 2 * weightScale eta alpha t u) • query a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq' : Measurable q := by
    exact (measurable_const : Measurable (fun _ : Ω =>
      Real.sqrt 2 * weightScale eta alpha t u)).smul hq
  have hqb' (a : Ω) : ‖q a‖ ≤ B := by
    dsimp [q, B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (weightScale_nonneg _ _ _ _))]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (weightScale_le_horizon heta halpha ht hut htH)
        (Real.sqrt_nonneg _)) (hqb a) (norm_nonneg _) (by positivity)
  have he : (fun z : Ω × E d => w z.1 * (⟪q z.1, z.2⟫ / Real.sqrt 2)) =
      (fun z => weightScale eta alpha t u * ⟪query z.1, z.2⟫ * w z.1) := by
    funext z
    dsimp [q]
    rw [real_inner_smul_left]
    field_simp
  have hc : C * (B * Real.sqrt (p-1) / Real.sqrt 2) =
      C * momentFactor eta H beta p := by
    dsimp [B, momentFactor]
    field_simp
  simpa only [he, hc] using
    adaptedGaussianStep_memLp_bound p B C hp hB hC w q hw hq' hqb' hwlp

/-- Integrability is proved before applying Fubini; no cancellation of an undefined
Bochner integral is used. No independence among different coefficients is assumed. -/
theorem physicalGaussianStep_integral_eq_zero [IsFiniteMeasure μ]
    (p beta C : ℝ) (hp : 2 ≤ p) (hbeta : 0 ≤ beta) (hC : 0 ≤ C)
    {eta alpha t u H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (ht : 0 ≤ t) (hut : u ≤ t) (htH : t ≤ H)
    (w : Ω → ℝ) (query : Ω → E d) (hw : Measurable w) (hq : Measurable query)
    (hqb : ∀ a, ‖query a‖ ≤ beta)
    (hwlp : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    Integrable (fun z => weightScale eta alpha t u * ⟪query z.1, z.2⟫ * w z.1)
      (μ.prod (stdGaussian (E d))) ∧
    (∫ z, weightScale eta alpha t u * ⟪query z.1, z.2⟫ * w z.1
      ∂μ.prod (stdGaussian (E d))) = 0 := by
  have hm := (physicalGaussianStep_memLp_bound p beta C hp hbeta hC
    heta halpha ht hut htH w query hw hq hqb hwlp).1
  have hi := hm.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have hz (a : Ω) :
      (∫ g, weightScale eta alpha t u * ⟪query a, g⟫ * w a
        ∂stdGaussian (E d)) = 0 := by
    rw [integral_mul_const, integral_const_mul,
      show (∫ g, ⟪query a, g⟫ ∂stdGaussian (E d)) = 0 from
        integral_strongDual_stdGaussian (innerSL ℝ (query a))]
    simp
  simp only [hz, integral_zero]

/-- The existing literal skeleton's shared statistic at fixed time coins. -/
def fixedCoinStatistic (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (c : Fin m → GaussianCoinSeed) (g : FixedGaussianSeed d m) : ℝ :=
  (skeleton d f eta alpha gamma g.2 t (List.ofFn fun i => (c i,g.1 i))).2.1

lemma measurable_fixedCoinStatistic (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : Fin m → GaussianCoinSeed) :
    Measurable (fixedCoinStatistic d m f eta alpha t gamma c) :=
  (measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : FixedGaussianSeed d m => t) Prod.snd
    (fun g i => (c i,g.1 i)) measurable_const measurable_snd
    (Measurable.of_eval fun i => measurable_const.prodMk
      ((measurable_pi_apply i).comp measurable_fst))).snd


/-- Finite geometric recurrence for the shared statistic's moment bound. -/
def statisticMomentBound (kappa : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + statisticMomentBound kappa n * kappa

lemma statisticMomentBound_nonneg {kappa : ℝ} (hk : 0 ≤ kappa) (n : ℕ) :
    0 ≤ statisticMomentBound kappa n := by
  induction n with
  | zero => simp [statisticMomentBound]
  | succ n ih => simp only [statisticMomentBound]; positivity

/-- Exact correspondence of the shared record statistic with its outer Gaussian step. -/
lemma fixedCoinStatistic_cons (d n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (c : Fin (n+1) → GaussianCoinSeed)
    (g : FixedGaussianSeed d n) (G : E d) :
    fixedCoinStatistic d (n+1) f eta alpha t gamma c (Fin.cons G g.1,g.2) =
      1 + weightScale eta alpha t (t*(1-(gaussianCoin (c 0))^2)) *
        ⟪f (t*(1-(gaussianCoin (c 0))^2))
          (fixedCoinProposal d n f eta alpha (t*(1-(gaussianCoin (c 0))^2))
            gamma (fun i => c i.succ) g), G⟫ *
        fixedCoinStatistic d n f eta alpha (t*(1-(gaussianCoin (c 0))^2))
          gamma (fun i => c i.succ) g := by
  simp only [fixedCoinStatistic, fixedCoinProposal, List.ofFn_succ, skeleton,
    Fin.cons_zero, Fin.cons_succ]

/-- Every literal finite-depth shared statistic has a finite `Lᵖ` bound.
This derives integrability from bounded measurable drift; it is not an extra
integrability assumption on the skeleton. Fixed coin arrays may contain endpoints. -/
theorem fixedCoinStatistic_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : Fin m → GaussianCoinSeed) :
    MemLp (fixedCoinStatistic d m f eta alpha t gamma c)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ∧
    eLpNorm (fixedCoinStatistic d m f eta alpha t gamma c)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ≤
      ENNReal.ofReal (statisticMomentBound (momentFactor eta H beta p) m) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  induction m generalizing t with
  | zero =>
    have he : fixedCoinStatistic d 0 f eta alpha t gamma c = fun _ => 1 := by
      funext g
      simp [fixedCoinStatistic, skeleton]
    rw [he]
    refine ⟨memLp_const 1, ?_⟩
    simp [statisticMomentBound, eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
  | succ n ih =>
    let u := t*(1-(gaussianCoin (c 0))^2)
    let tail := fun i : Fin n => c i.succ
    let W := fixedCoinStatistic d n f eta alpha u gamma tail
    let Q := fun g : FixedGaussianSeed d n =>
      f u (fixedCoinProposal d n f eta alpha u gamma tail g)
    let K := fun z : FixedGaussianSeed d n × E d =>
      weightScale eta alpha t u * ⟪Q z.1,z.2⟫ * W z.1
    let B := statisticMomentBound (momentFactor eta H beta p) n
    have hu : u ∈ Icc (0:ℝ) t := innerTime_mem ht (c 0)
    have hi := ih u hu.1 (hu.2.trans htH) tail
    have hW : Measurable W := measurable_fixedCoinStatistic d n f hf eta alpha u gamma hg tail
    have hQ : Measurable Q := hf.comp (measurable_const.prodMk
      (measurable_fixedCoinProposal d n f hf eta alpha u gamma hg tail))
    have hB : 0 ≤ B := statisticMomentBound_nonneg (momentFactor_nonneg hbeta) n
    have hs := physicalGaussianStep_memLp_bound p beta B hp hbeta hB
      heta halpha ht hu.2 htH W Q hW hQ (fun g => hfb u _) hi.2
    have hsum_bound : eLpNorm (fun z => 1 + K z) (ENNReal.ofReal p)
        ((fixedGaussianLaw d n).prod (stdGaussian (E d))) ≤
        ENNReal.ofReal (statisticMomentBound (momentFactor eta H beta p) (n+1)) := by
      calc
        _ ≤ eLpNorm (fun _ => (1:ℝ)) (ENNReal.ofReal p)
              ((fixedGaussianLaw d n).prod (stdGaussian (E d))) +
            eLpNorm K (ENNReal.ofReal p)
              ((fixedGaussianLaw d n).prod (stdGaussian (E d))) :=
          eLpNorm_add_le hp1
        _ ≤ 1 + ENNReal.ofReal (B * momentFactor eta H beta p) := by
          simpa [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top] using add_le_add_left hs.2 1
        _ = _ := by
          rw [statisticMomentBound, ENNReal.ofReal_add (by norm_num)
            (mul_nonneg hB (momentFactor_nonneg hbeta))]
          simp only [ENNReal.ofReal_one, B]
    have hm := measurable_fixedCoinStatistic d (n+1) f hf eta alpha t gamma hg c
    have hpres := fixedGaussian_cons_preserving d n
    have he : fixedCoinStatistic d (n+1) f eta alpha t gamma c ∘
        (fun z : FixedGaussianSeed d n × E d => (Fin.cons z.2 z.1.1,z.1.2)) =
        (fun z => 1 + K z) := by
      funext z
      exact fixedCoinStatistic_cons d n f eta alpha t gamma c z.1 z.2
    have hnorm := eLpNorm_comp_measurePreserving
      (p := ENNReal.ofReal p) hm.aestronglyMeasurable hpres
    rw [he] at hnorm
    have hb := hnorm.symm.trans_le hsum_bound
    exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩


/-- The literal shared statistic has mean one for every fixed coin array.
This is the mass identity only, independent of any SDE/parametrix identification. -/
theorem fixedCoinStatistic_integral_eq_one (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (c : Fin m → GaussianCoinSeed) :
    Integrable (fixedCoinStatistic d m f eta alpha t gamma c) (fixedGaussianLaw d m) ∧
    (∫ g, fixedCoinStatistic d m f eta alpha t gamma c g ∂fixedGaussianLaw d m) = 1 := by
  have hall := fixedCoinStatistic_memLp_bound d m f hf beta 2 hbeta (by norm_num)
    hfb heta halpha t ht le_rfl gamma hg c
  have hi := hall.1.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  cases m with
  | zero => simp [fixedCoinStatistic, skeleton]
  | succ n =>
    let u := t*(1-(gaussianCoin (c 0))^2)
    let tail := fun i : Fin n => c i.succ
    let W := fixedCoinStatistic d n f eta alpha u gamma tail
    let Q := fun g : FixedGaussianSeed d n =>
      f u (fixedCoinProposal d n f eta alpha u gamma tail g)
    let B := statisticMomentBound (momentFactor eta t beta 2) n
    have hu : u ∈ Icc (0:ℝ) t := innerTime_mem ht (c 0)
    have hinner := fixedCoinStatistic_memLp_bound d n f hf beta 2 hbeta (by norm_num)
      hfb heta halpha u hu.1 hu.2 gamma hg tail
    have hW : Measurable W := measurable_fixedCoinStatistic d n f hf eta alpha u gamma hg tail
    have hQ : Measurable Q := hf.comp (measurable_const.prodMk
      (measurable_fixedCoinProposal d n f hf eta alpha u gamma hg tail))
    have hB : 0 ≤ B := statisticMomentBound_nonneg (momentFactor_nonneg hbeta) n
    have hs := physicalGaussianStep_integral_eq_zero 2 beta B (by norm_num) hbeta hB
      heta halpha ht hu.2 le_rfl W Q hW hQ (fun g => hfb u _) hinner.2
    have hpres := fixedGaussian_cons_preserving d n
    have he := integral_map hpres.aemeasurable
      (hpres.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hpres.map_eq] at he
    rw [he]
    simp only [fixedCoinStatistic_cons]
    change (∫ z, 1 + weightScale eta alpha t u * ⟪Q z.1,z.2⟫ * W z.1
      ∂(fixedGaussianLaw d n).prod (stdGaussian (E d))) = 1
    rw [integral_add (integrable_const _) hs.1, hs.2]
    simp

end SqrtDiffusion.Simulation.PhysicalTime
