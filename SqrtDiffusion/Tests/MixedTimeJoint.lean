import SqrtDiffusion.Tests.MixedTimePrecision
import SqrtDiffusion.Tests.MixedTimeJeffreys

/-! # Actual two-Gaussian mixed-time statistic and deterministic Jeffreys remainder -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeLeadingComponent (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) : ℝ :=
  ⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache v⟫ -
    v * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)

def exactMixedTimeStatistic (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  (v - 1) * (exactMixedTimeComponent prior s z cache v a g.2 -
    exactMixedTimeComponent prior s z cache 1 a g.1)

def mixedTimeLinearProxy (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v : ℝ) : ℝ :=
  (v - 1) * (mixedTimeLeadingComponent prior s z cache v - mixedTimeLeadingComponent prior s z cache 1)

/-- The trace coefficients have the same negative sign at both nominal points. -/
theorem mixedTimeLinearProxy_sub_jeffreys (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v : ℝ} (hv : 0 < v) :
    mixedTimeLinearProxy prior s z cache v -
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))).toReal =
      -(v - 1) ^ 2 / 2 * (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v) +
        Matrix.trace (mixedTimeCovarianceMatrix prior s z cache 1)) +
      (v ^ 2 - 1) / 2 * (‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 -
        ‖mixedTimeMeanOffset prior s z cache 1‖ ^ 2) := by
  rw [toReal_jeffreys_mixedTime prior s z cache hv]
  unfold mixedTimeLinearProxy mixedTimeLeadingComponent
  rw [inner_sub_right]
  ring

/-- Conditional product-law assembly; its component premises are proved in MixedTimePrecision. -/
theorem exactMixedTimeStatistic_proxy_memLp_bound (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (v a p B0 Bv : ℝ) (hv : 1 ≤ v) (hp : 2 ≤ p) (hB0 : 0 ≤ B0) (hBv : 0 ≤ Bv)
    (h0 : MemLp (fun g => exactMixedTimeComponent prior s z cache 1 a g -
      mixedTimeLeadingComponent prior s z cache 1) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)))
    (hv' : MemLp (fun g => exactMixedTimeComponent prior s z cache v a g -
      mixedTimeLeadingComponent prior s z cache v) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)))
    (hb0 : eLpNorm (fun g => exactMixedTimeComponent prior s z cache 1 a g -
      mixedTimeLeadingComponent prior s z cache 1) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal B0)
    (hbv : eLpNorm (fun g => exactMixedTimeComponent prior s z cache v a g -
      mixedTimeLeadingComponent prior s z cache v) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal Bv) :
    MemLp (fun g => exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (fun g => exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal ((v - 1) * (Bv + B0)) := by
  let F0 := fun g => exactMixedTimeComponent prior s z cache 1 a g - mixedTimeLeadingComponent prior s z cache 1
  let Fv := fun g => exactMixedTimeComponent prior s z cache v a g - mixedTimeLeadingComponent prior s z cache v
  have h0p := h0.comp_measurePreserving (measurePreserving_fst (μ := stdGaussian (EuclideanSpace ℝ ι))
    (ν := stdGaussian (EuclideanSpace ℝ ι)))
  have hvp := hv'.comp_measurePreserving (measurePreserving_snd (μ := stdGaussian (EuclideanSpace ℝ ι))
    (ν := stdGaussian (EuclideanSpace ℝ ι)))
  have heq : (fun g => exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v) =
      (v - 1) • ((Fv ∘ Prod.snd) - (F0 ∘ Prod.fst)) := by
    funext g
    unfold exactMixedTimeStatistic mixedTimeLinearProxy F0 Fv
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
    ring
  rw [heq]
  refine ⟨(hvp.sub h0p).const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by linarith : 0 ≤ v - 1)]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  apply (mul_le_mul' le_rfl (eLpNorm_sub_le hp1)).trans
  rw [eLpNorm_comp_measurePreserving hv'.aestronglyMeasurable measurePreserving_snd,
    eLpNorm_comp_measurePreserving h0.aestronglyMeasurable measurePreserving_fst]
  apply (mul_le_mul' le_rfl (add_le_add hbv hb0)).trans_eq
  rw [← ENNReal.ofReal_add hBv hB0, ← ENNReal.ofReal_mul (by linarith : 0 ≤ v - 1)]

/-- Genuine source moment/covariance hypotheses at one of the actual nominal points. -/
def mixedTimeMomentConditions (s : ℝ) (z cache : EuclideanSpace ℝ ι) (w c0 C0 D L : ℝ) : Prop :=
  ‖mixedTimeMeanOffset prior s z cache w‖ ^ 2 ≤ L ∧
  Real.sqrt (Posterior.frobeniusSq (mixedTimeCovarianceMatrix prior s z cache w)) ≤ L ∧
  Integrable (fun x => Real.exp (c0 * fluctuationStatistic (mixedTimeResidual prior s z cache w)
    (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint z cache w) x)))
    (Channel.posterior prior (s + Real.log w) (cachedEulerPoint z cache w)) ∧
  (∫ x, Real.exp (c0 * fluctuationStatistic (mixedTimeResidual prior s z cache w)
    (Channel.posteriorFluctuation prior (s + Real.log w) (cachedEulerPoint z cache w) x))
    ∂Channel.posterior prior (s + Real.log w) (cachedEulerPoint z cache w)) ≤ Real.exp (C0 * D)

/-- Actual product-law error bound with every component premise discharged to the source moments. -/
theorem exactMixedTimeStatistic_proxy_bound_from_moments (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (v a p c0 C0 rate D L : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D)
    (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ w : ℝ, w = 1 ∨ w = v → mixedTimeMomentConditions prior s z cache w c0 C0 D L)
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)) :
    MemLp (fun g => exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (fun g => exactMixedTimeStatistic prior s z cache v a g - mixedTimeLinearProxy prior s z cache v)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal ((v - 1) * (2 * mixedTimeEvenBudget c0 C0 rate D p a L +
        (v + 1) * mixedTimeOddBudget rate p L)) := by
  obtain ⟨hζ0, hcov0, hexp0, hbound0⟩ := hm 1 (Or.inl rfl)
  obtain ⟨hζv, hcovv, hexpv, hboundv⟩ := hm v (Or.inr rfl)
  have h0 := mixedTimeComponent_memLp_bound prior s z cache 1 a p c0 C0 rate D L
    le_rfl (by norm_num) ha hp hc0 hD hrate hK0 hL hLD hζ0 hcov0 hexp0 hbound0 hprec
  have hv := mixedTimeComponent_memLp_bound prior s z cache v a p c0 C0 rate D L
    hvlo hvhi ha hp hc0 hD hrate hK0 hL hLD hζv hcovv hexpv hboundv hprec
  have hBE : 0 ≤ mixedTimeEvenBudget c0 C0 rate D p a L := by unfold mixedTimeEvenBudget; positivity
  have hBO : 0 ≤ mixedTimeOddBudget rate p L := by unfold mixedTimeOddBudget; positivity
  have hj := exactMixedTimeStatistic_proxy_memLp_bound prior s z cache v a p
    (mixedTimeEvenBudget c0 C0 rate D p a L + 1 * mixedTimeOddBudget rate p L)
    (mixedTimeEvenBudget c0 C0 rate D p a L + v * mixedTimeOddBudget rate p L)
    hvlo hp (by positivity) (by positivity) h0.1 hv.1 h0.2 hv.2
  refine ⟨hj.1, hj.2.trans_eq ?_⟩
  congr 1
  ring

end SqrtDiffusion.Tests
