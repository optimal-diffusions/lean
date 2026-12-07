import SqrtDiffusion.Simulation.PhysicalTimeRandomMoments

/-!
# Explicit physical-time small-moment deviation bound

For the literal shared statistic, the moment recurrence gives
`norm (U - 1) <= kappa / (1 - kappa)` when `0 <= kappa < 1`.
The threshold `kappa <= 1/5` is an explicit formal sufficient condition for
`norm (U - 1) <= 1/4`; the frozen manuscript specifies only sufficiently small
radius and does not state this numerical threshold.

Frozen manuscript SHA256:
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
lines 2689–2692. No parametrix estimator or target-density accuracy is asserted.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The finite statistic recurrence is bounded by the convergent geometric series. -/
lemma statisticMomentBound_le_geometric {kappa : ℝ}
    (hk : 0 ≤ kappa) (hk1 : kappa < 1) (m : ℕ) :
    statisticMomentBound kappa m ≤ 1 / (1-kappa) := by
  have hden : 0 < 1-kappa := sub_pos.mpr hk1
  induction m with
  | zero =>
    simp only [statisticMomentBound]
    apply (le_div_iff₀ hden).mpr
    linarith
  | succ m ih =>
    simp only [statisticMomentBound]
    calc
      _ ≤ 1 + (1 / (1-kappa)) * kappa :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right ih hk)
      _ = _ := by field_simp; ring

/-- Exact finite-depth fixed-coin deviation bound. The outer Gaussian recurrence
controls `U-1` directly; no independence among prefix products is needed. -/
theorem fixedCoinStatistic_sub_one_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : CoinArray m)
    (hk1 : momentFactor eta H beta p < 1) :
    MemLp (fun g => fixedCoinStatistic d m f eta alpha t gamma c g - 1)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ∧
    eLpNorm (fun g => fixedCoinStatistic d m f eta alpha t gamma c g - 1)
      (ENNReal.ofReal p) (fixedGaussianLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p / (1-momentFactor eta H beta p)) := by
  have hk : 0 ≤ momentFactor eta H beta p := momentFactor_nonneg hbeta
  cases m with
  | zero =>
    have he : (fun g => fixedCoinStatistic d 0 f eta alpha t gamma c g - 1) =
        (fun _ => (0:ℝ)) := by
      funext g
      simp [fixedCoinStatistic, skeleton]
    rw [he]
    exact ⟨memLp_const 0, by simp⟩
  | succ m =>
    let u := t*(1-(gaussianCoin (c 0))^2)
    let tail := fun i : Fin m => c i.succ
    let W := fixedCoinStatistic d m f eta alpha u gamma tail
    let Q := fun g : FixedGaussianSeed d m =>
      f u (fixedCoinProposal d m f eta alpha u gamma tail g)
    let B := statisticMomentBound (momentFactor eta H beta p) m
    have hu : u ∈ Icc (0:ℝ) t := innerTime_mem ht (c 0)
    have hi := fixedCoinStatistic_memLp_bound d m f hf beta p hbeta hp hfb
      heta halpha u hu.1 (hu.2.trans htH) gamma hg tail
    have hW : Measurable W := measurable_fixedCoinStatistic d m f hf eta alpha u gamma hg tail
    have hQ : Measurable Q := hf.comp (measurable_const.prodMk
      (measurable_fixedCoinProposal d m f hf eta alpha u gamma hg tail))
    have hB : 0 ≤ B := statisticMomentBound_nonneg hk m
    have hs := physicalGaussianStep_memLp_bound p beta B hp hbeta hB
      heta halpha ht hu.2 htH W Q hW hQ (fun g => hfb u _) hi.2
    have hm := (measurable_fixedCoinStatistic d (m+1) f hf eta alpha t gamma hg c).sub_const 1
    have hpres := fixedGaussian_cons_preserving d m
    have he : (fun g => fixedCoinStatistic d (m+1) f eta alpha t gamma c g - 1) ∘
        (fun z : FixedGaussianSeed d m × E d => (Fin.cons z.2 z.1.1,z.1.2)) =
        (fun z => weightScale eta alpha t u * ⟪Q z.1,z.2⟫ * W z.1) := by
      funext z
      simp only [Function.comp_def, fixedCoinStatistic_cons, add_sub_cancel_left]
      ring
    have hnorm := eLpNorm_comp_measurePreserving
      (p := ENNReal.ofReal p) hm.aestronglyMeasurable hpres
    rw [he] at hnorm
    have hreal : B * momentFactor eta H beta p ≤
        momentFactor eta H beta p / (1-momentFactor eta H beta p) := by
      calc
        _ ≤ (1 / (1-momentFactor eta H beta p)) * momentFactor eta H beta p :=
          mul_le_mul_of_nonneg_right (statisticMomentBound_le_geometric hk hk1 m) hk
        _ = _ := by ring
    have hb := hnorm.symm.trans_le (hs.2.trans (ENNReal.ofReal_le_ofReal hreal))
    exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

/-- The same deviation bound after integrating the actual random time coins. -/
theorem jointStatistic_sub_one_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hk1 : momentFactor eta H beta p < 1) :
    MemLp (fun q => jointStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (jointProposalLaw d m) ∧
    eLpNorm (fun q => jointStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (jointProposalLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p / (1-momentFactor eta H beta p)) :=
  memLp_prod_of_uniform_section_bound _
    ((measurable_jointStatistic d m f hf eta alpha t gamma hg).sub_const 1)
    p _ (by linarith) (fun c =>
      (fixedCoinStatistic_sub_one_memLp_bound d m f hf beta p hbeta hp hfb
        heta halpha t ht htH gamma hg c hk1).2)

/-- The exact shared statistic's deviation bound under the full actual sampler seed law. -/
theorem seedStatistic_sub_one_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hk1 : momentFactor eta H beta p < 1) :
    MemLp (fun q => seedStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (seedLaw d m) ∧
    eLpNorm (fun q => seedStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (seedLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p / (1-momentFactor eta H beta p)) := by
  have hs := jointStatistic_sub_one_memLp_bound d m f hf beta p hbeta hp hfb
    heta halpha t ht htH gamma hg hk1
  have hm := seedToJointProposal_preserving d m
  have hfun : (fun q => seedStatistic d m f eta alpha t gamma q - 1) =
      (fun q => jointStatistic d m f eta alpha t gamma q - 1) ∘ seedToJointProposal d m := by
    funext q
    rw [seedStatistic_eq_jointStatistic]
    rfl
  rw [hfun]
  refine ⟨hs.1.comp_measurePreserving hm, ?_⟩
  exact (eLpNorm_comp_measurePreserving hs.1.aestronglyMeasurable hm).trans_le hs.2

/-- The numerical threshold `1/5` is a formal sufficient threshold, not a source constant. -/
lemma deviationRatio_le_quarter {kappa : ℝ} (hk : kappa ≤ 1/5) :
    kappa / (1-kappa) ≤ 1/4 := by
  have hden : 0 < 1-kappa := by linarith
  apply (div_le_iff₀ hden).mpr
  linarith

/-- Explicit sufficient smallness condition for the manuscript's `1/4` deviation
conclusion, under the actual full seed law. The manuscript itself leaves the
smallness constant unspecified; `kappa ≤ 1/5` is this formal corollary's threshold. -/
theorem seedStatistic_sub_one_le_quarter (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5) :
    MemLp (fun q => seedStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (seedLaw d m) ∧
    eLpNorm (fun q => seedStatistic d m f eta alpha t gamma q - 1)
      (ENNReal.ofReal p) (seedLaw d m) ≤ ENNReal.ofReal (1/4 : ℝ) := by
  have hs := seedStatistic_sub_one_memLp_bound d m f hf beta p hbeta hp hfb
    heta halpha t ht htH gamma hg (by linarith)
  exact ⟨hs.1, hs.2.trans (ENNReal.ofReal_le_ofReal (deviationRatio_le_quarter hsmall))⟩

end SqrtDiffusion.Simulation.PhysicalTime
