import SqrtDiffusion.Simulation.PhysicalTimeCentering

/-!
# Literal physical-time prefix coefficient moments

For every fixed coin array and every actual order `n ≤ m`, this module bounds
`A_n`, the product of the first `n` weights in the existing skeleton record.
Only positive orders are centered; the order-zero coefficient is one.
These are finite Gaussian facts, not a parametrix/SDE estimator identity.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The literal manuscript coefficient `A_n` from the already-defined record weights. -/
def fixedCoinCoefficient (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (c : Fin m → GaussianCoinSeed) (g : FixedGaussianSeed d m) : ℝ :=
  ((skeleton d f eta alpha gamma g.2 t (List.ofFn fun i => (c i,g.1 i))).2.2.1.take n).prod

@[simp] lemma fixedCoinCoefficient_zero (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (c : Fin m → GaussianCoinSeed)
    (g : FixedGaussianSeed d m) : fixedCoinCoefficient d m 0 f eta alpha t gamma c g = 1 := by
  simp [fixedCoinCoefficient]

/-- Splitting off the outermost Gaussian gives exactly the positive-order recurrence. -/
lemma fixedCoinCoefficient_cons (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (c : Fin (m+1) → GaussianCoinSeed)
    (g : FixedGaussianSeed d m) (G : E d) :
    fixedCoinCoefficient d (m+1) (n+1) f eta alpha t gamma c (Fin.cons G g.1,g.2) =
      weightScale eta alpha t (t*(1-(gaussianCoin (c 0))^2)) *
        ⟪f (t*(1-(gaussianCoin (c 0))^2))
          (fixedCoinProposal d m f eta alpha (t*(1-(gaussianCoin (c 0))^2))
            gamma (fun i => c i.succ) g), G⟫ *
        fixedCoinCoefficient d m n f eta alpha (t*(1-(gaussianCoin (c 0))^2))
          gamma (fun i => c i.succ) g := by
  simp only [fixedCoinCoefficient, fixedCoinProposal, List.ofFn_succ, skeleton,
    Fin.cons_zero, Fin.cons_succ, List.take_succ_cons, List.prod_cons]

lemma measurable_fixedCoinCoefficient (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : Fin m → GaussianCoinSeed) :
    Measurable (fixedCoinCoefficient d m n f eta alpha t gamma c) := by
  induction m generalizing n t with
  | zero =>
    have he : fixedCoinCoefficient d 0 n f eta alpha t gamma c = fun _ => 1 := by
      funext g
      simp [fixedCoinCoefficient, skeleton]
    rw [he]
    exact measurable_const
  | succ m ih =>
    cases n with
    | zero =>
      have he : fixedCoinCoefficient d (m+1) 0 f eta alpha t gamma c = fun _ => 1 := by
        funext g
        exact fixedCoinCoefficient_zero _ _ _ _ _ _ _ _ _
      rw [he]
      exact measurable_const
    | succ n =>
      let u := t*(1-(gaussianCoin (c 0))^2)
      let tail := fun i : Fin m => c i.succ
      let T : FixedGaussianSeed d (m+1) → FixedGaussianSeed d m :=
        fun g => ((fun i => g.1 i.succ),g.2)
      have hT : Measurable T :=
        (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_fst).prodMk
          measurable_snd
      have hW := (ih n u tail).comp hT
      have hQ : Measurable (fun g : FixedGaussianSeed d (m+1) =>
          f u (fixedCoinProposal d m f eta alpha u gamma tail (T g))) :=
        hf.comp (measurable_const.prodMk
        ((measurable_fixedCoinProposal d m f hf eta alpha u gamma hg tail).comp hT))
      have hG : Measurable (fun g : FixedGaussianSeed d (m+1) => g.1 0) :=
        (measurable_pi_apply 0).comp measurable_fst
      have he : fixedCoinCoefficient d (m+1) (n+1) f eta alpha t gamma c =
          fun g => weightScale eta alpha t u *
            ⟪f u (fixedCoinProposal d m f eta alpha u gamma tail (T g)),g.1 0⟫ *
            fixedCoinCoefficient d m n f eta alpha u gamma tail (T g) := by
        funext g
        simp only [fixedCoinCoefficient, fixedCoinProposal, List.ofFn_succ, skeleton,
          List.take_succ_cons, List.prod_cons, T, tail, u]
      rw [he]
      exact (measurable_const.mul (hQ.inner hG)).mul hW

/-- Dimension-free real-order bound for the actual reused prefix coefficient.
No independence among the different prefix products is asserted or needed. -/
theorem fixedCoinCoefficient_memLp_bound (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : Fin m → GaussianCoinSeed) :
    MemLp (fixedCoinCoefficient d m n f eta alpha t gamma c)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ∧
    eLpNorm (fixedCoinCoefficient d m n f eta alpha t gamma c)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p ^ n) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  induction m generalizing n t with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    have he : fixedCoinCoefficient d 0 0 f eta alpha t gamma c = fun _ => 1 := by
      funext g
      exact fixedCoinCoefficient_zero _ _ _ _ _ _ _ _ _
    rw [he]
    refine ⟨memLp_const 1, ?_⟩
    simp [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
  | succ m ih =>
    cases n with
    | zero =>
      have he : fixedCoinCoefficient d (m+1) 0 f eta alpha t gamma c = fun _ => 1 := by
        funext g
        exact fixedCoinCoefficient_zero _ _ _ _ _ _ _ _ _
      rw [he]
      refine ⟨memLp_const 1, ?_⟩
      simp [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top]
    | succ n =>
      let u := t*(1-(gaussianCoin (c 0))^2)
      let tail := fun i : Fin m => c i.succ
      let W := fixedCoinCoefficient d m n f eta alpha u gamma tail
      let Q := fun g : FixedGaussianSeed d m =>
        f u (fixedCoinProposal d m f eta alpha u gamma tail g)
      have hu : u ∈ Icc (0:ℝ) t := innerTime_mem ht (c 0)
      have hi := ih n (Nat.le_of_succ_le_succ hn) u hu.1 (hu.2.trans htH) tail
      have hW : Measurable W := measurable_fixedCoinCoefficient d m n f hf eta alpha u gamma hg tail
      have hQ : Measurable Q := hf.comp (measurable_const.prodMk
        (measurable_fixedCoinProposal d m f hf eta alpha u gamma hg tail))
      have hs := physicalGaussianStep_memLp_bound p beta (momentFactor eta H beta p ^ n)
        hp hbeta (pow_nonneg (momentFactor_nonneg hbeta) n)
        heta halpha ht hu.2 htH W Q hW hQ (fun g => hfb u _) hi.2
      have hm := measurable_fixedCoinCoefficient d (m+1) (n+1) f hf eta alpha t gamma hg c
      have hpres := fixedGaussian_cons_preserving d m
      have he : fixedCoinCoefficient d (m+1) (n+1) f eta alpha t gamma c ∘
          (fun z : FixedGaussianSeed d m × E d => (Fin.cons z.2 z.1.1,z.1.2)) =
          (fun z => weightScale eta alpha t u * ⟪Q z.1,z.2⟫ * W z.1) := by
        funext z
        exact fixedCoinCoefficient_cons d m n f eta alpha t gamma c z.1 z.2
      have hnorm := eLpNorm_comp_measurePreserving
        (p := ENNReal.ofReal p) hm.aestronglyMeasurable hpres
      rw [he] at hnorm
      have hb := hnorm.symm.trans_le hs.2
      rw [← pow_succ] at hb
      exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩


/-- Every positive-order literal prefix coefficient is integrable and centered.
The strict condition `0 < n` is essential: `A_0 = 1` instead. -/
theorem fixedCoinCoefficient_integral_eq_zero (d m n : ℕ) (hn : n ≤ m) (hnpos : 0 < n)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (c : Fin m → GaussianCoinSeed) :
    Integrable (fixedCoinCoefficient d m n f eta alpha t gamma c) (fixedGaussianLaw d m) ∧
    (∫ g, fixedCoinCoefficient d m n f eta alpha t gamma c g ∂fixedGaussianLaw d m) = 0 := by
  have hall := fixedCoinCoefficient_memLp_bound d m n hn f hf beta 2 hbeta (by norm_num)
    hfb heta halpha t ht le_rfl gamma hg c
  have hi := hall.1.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      let u := t*(1-(gaussianCoin (c 0))^2)
      let tail := fun i : Fin m => c i.succ
      let W := fixedCoinCoefficient d m n f eta alpha u gamma tail
      let Q := fun g : FixedGaussianSeed d m =>
        f u (fixedCoinProposal d m f eta alpha u gamma tail g)
      have hu : u ∈ Icc (0:ℝ) t := innerTime_mem ht (c 0)
      have hinner := fixedCoinCoefficient_memLp_bound d m n (Nat.le_of_succ_le_succ hn)
        f hf beta 2 hbeta (by norm_num) hfb heta halpha u hu.1 hu.2 gamma hg tail
      have hW : Measurable W := measurable_fixedCoinCoefficient d m n f hf eta alpha u gamma hg tail
      have hQ : Measurable Q := hf.comp (measurable_const.prodMk
        (measurable_fixedCoinProposal d m f hf eta alpha u gamma hg tail))
      have hs := physicalGaussianStep_integral_eq_zero 2 beta (momentFactor eta t beta 2 ^ n)
        (by norm_num) hbeta (pow_nonneg (momentFactor_nonneg hbeta) n)
        heta halpha ht hu.2 le_rfl W Q hW hQ (fun g => hfb u _) hinner.2
      have hpres := fixedGaussian_cons_preserving d m
      have he := integral_map hpres.aemeasurable
        (hpres.map_eq.symm ▸ hi.aestronglyMeasurable)
      rw [hpres.map_eq] at he
      rw [he]
      simp only [fixedCoinCoefficient_cons]
      exact hs.2

end SqrtDiffusion.Simulation.PhysicalTime
