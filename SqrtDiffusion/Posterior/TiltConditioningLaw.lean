import SqrtDiffusion.Posterior.EulerTiltExponent
import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import Mathlib.Probability.ConditionalProbability

/-! # Actual probability restriction for Gaussian tilt conditioning -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The conditioning event controls norm and residual projection separately. -/
def tiltConditioningSet (r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) : Set Ω :=
  {ω | ‖U ω‖ ≤ R ∧ |⟪r, U ω⟫| ≤ R ^ 2}

/-- The actual restricted law is Mathlib's normalized measure restriction. -/
def tiltConditioningLaw (μ : Measure Ω) (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) : Measure Ω := μ[|tiltConditioningSet r U R]

def tiltConditioningMean (μ : Measure Ω) (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) : EuclideanSpace ℝ ι :=
  ∫ ω, U ω ∂tiltConditioningLaw μ r U R

theorem measurableSet_tiltConditioningSet (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    MeasurableSet (tiltConditioningSet r U R) := by
  have hp : Measurable (fun ω => |⟪r, U ω⟫|) := by fun_prop
  exact (measurableSet_le hU.norm measurable_const).inter (measurableSet_le hp measurable_const)

omit [MeasurableSpace Ω] in
theorem tiltConditioningSet_compl_subset (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) (hR : 0 ≤ R) :
    (tiltConditioningSet r U R)ᶜ ⊆ {ω | R ^ 2 ≤ eulerTiltStatistic r (U ω)} := by
  intro ω hω
  change ¬ (‖U ω‖ ≤ R ∧ |⟪r, U ω⟫| ≤ R ^ 2) at hω
  change R ^ 2 ≤ ‖U ω‖ ^ 2 + |⟪r, U ω⟫|
  by_cases hn : ‖U ω‖ ≤ R
  · have hp : R ^ 2 < |⟪r, U ω⟫| := lt_of_not_ge (fun h => hω ⟨hn, h⟩)
    nlinarith [sq_nonneg ‖U ω‖]
  · have hn' : R < ‖U ω‖ := lt_of_not_ge hn
    nlinarith [abs_nonneg ⟪r, U ω⟫, norm_nonneg (U ω)]

/-- The actual exponential moment controls the exceptional mass, retaining exp(K). -/
theorem real_measure_tiltConditioningSet_compl_le [IsFiniteMeasure μ]
    (r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (c K R : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    μ.real (tiltConditioningSet r U R)ᶜ ≤ Real.exp (K - c * R ^ 2) :=
  (measureReal_mono (tiltConditioningSet_compl_subset r U R hR)).trans
    (real_measure_tail_le_of_moment_bound (measurable_eulerTiltStatistic r hU) hc hexp hK)

variable [IsProbabilityMeasure μ]

theorem real_measure_tiltConditioningSet_ge_half
    (r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (c K R : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) :
    1 / 2 ≤ μ.real (tiltConditioningSet r U R) := by
  have h := real_measure_tiltConditioningSet_compl_le r U hU c K R hc hR hexp hK
  have he : Real.exp (K - c * R ^ 2) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hs := measureReal_add_measureReal_compl (μ := μ) (measurableSet_tiltConditioningSet r U hU R)
  rw [probReal_univ] at hs
  linarith

theorem isProbabilityMeasure_tiltConditioningLaw
    (r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (R : ℝ)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    IsProbabilityMeasure (tiltConditioningLaw μ r U R) := cond_isProbabilityMeasure hA

omit [IsProbabilityMeasure μ] in
/-- Conditional integrals are exactly normalized restricted Bochner integrals. -/
theorem integral_tiltConditioningLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Ω → E) (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (R : ℝ) :
    (∫ ω, f ω ∂tiltConditioningLaw μ r U R) =
      (μ.real (tiltConditioningSet r U R))⁻¹ • ∫ ω in tiltConditioningSet r U R, f ω ∂μ := by
  rw [tiltConditioningLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
  rfl

omit [IsProbabilityMeasure μ] in
theorem ae_tiltConditioningLaw_bounds (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) :
    ∀ᵐ ω ∂tiltConditioningLaw μ r U R, ‖U ω‖ ≤ R ∧ |⟪r, U ω⟫| ≤ R ^ 2 :=
  ae_cond_mem (measurableSet_tiltConditioningSet r U hU R)

omit [IsProbabilityMeasure μ] in
/-- Restricted support gives genuine membership at every exponent. -/
theorem memLp_tiltConditioningLaw (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (p : ℝ≥0∞) :
    MemLp U p (tiltConditioningLaw μ r U R) := by
  have : IsFiniteMeasure (tiltConditioningLaw μ r U R) := by unfold tiltConditioningLaw; infer_instance
  exact MemLp.of_bound hU.aestronglyMeasurable R
    ((ae_tiltConditioningLaw_bounds r U hU R).mono fun _ h => h.1)

omit [IsProbabilityMeasure μ] in
theorem memLp_tiltConditioningLaw_projection (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω => ⟪r, U ω⟫) p (tiltConditioningLaw μ r U R) := by
  have : IsFiniteMeasure (tiltConditioningLaw μ r U R) := by unfold tiltConditioningLaw; infer_instance
  apply MemLp.of_bound (by fun_prop) (R ^ 2)
  exact (ae_tiltConditioningLaw_bounds r U hU R).mono fun _ h => by simpa only [Real.norm_eq_abs] using h.2

omit [IsProbabilityMeasure μ] in
/-- Centering identifies the restricted mean with the signed discarded vector tail. -/
theorem tiltConditioningMean_eq_neg_tail (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (R : ℝ) (hcenter : ∫ ω, U ω ∂μ = 0) :
    tiltConditioningMean μ r U R = -(μ.real (tiltConditioningSet r U R))⁻¹ •
      ∫ ω in (tiltConditioningSet r U R)ᶜ, U ω ∂μ := by
  rw [tiltConditioningMean, integral_tiltConditioningLaw]
  have h := integral_add_compl (measurableSet_tiltConditioningSet r U hU R) hiU
  rw [hcenter] at h
  have he : (∫ ω in tiltConditioningSet r U R, U ω ∂μ) =
      -(∫ ω in (tiltConditioningSet r U R)ᶜ, U ω ∂μ) := eq_neg_of_add_eq_zero_left h
  rw [he, smul_neg, neg_smul]

omit [IsProbabilityMeasure μ] in
theorem norm_tiltConditioningMean_le_tail (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (R : ℝ) (hcenter : ∫ ω, U ω ∂μ = 0) :
    ‖tiltConditioningMean μ r U R‖ ≤ (μ.real (tiltConditioningSet r U R))⁻¹ *
      ∫ ω in (tiltConditioningSet r U R)ᶜ, ‖U ω‖ ∂μ := by
  rw [tiltConditioningMean_eq_neg_tail r U hU hiU R hcenter, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

omit [IsProbabilityMeasure μ] in
/-- The residual projection uses its own scalar tail, never a residual norm factor. -/
theorem abs_inner_tiltConditioningMean_le_tail (r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (R : ℝ) (hcenter : ∫ ω, U ω ∂μ = 0) :
    |⟪r, tiltConditioningMean μ r U R⟫| ≤ (μ.real (tiltConditioningSet r U R))⁻¹ *
      ∫ ω in (tiltConditioningSet r U R)ᶜ, |⟪r, U ω⟫| ∂μ := by
  rw [tiltConditioningMean_eq_neg_tail r U hU hiU R hcenter, inner_smul_right, abs_mul,
    abs_neg, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg), ← integral_inner hiU.integrableOn r]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ.restrict (tiltConditioningSet r U R)ᶜ) (fun ω => ⟪r, U ω⟫))) (by positivity)

/-- Positive conditioning mass is derived from the actual moment and cutoff. -/
theorem isProbabilityMeasure_tiltConditioningLaw_of_moment
    (r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (c K R : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcut : K + Real.log 2 ≤ c * R ^ 2) :
    IsProbabilityMeasure (tiltConditioningLaw μ r U R) := by
  apply isProbabilityMeasure_tiltConditioningLaw r U R
  intro hz
  have h := real_measure_tiltConditioningSet_ge_half r U hU c K R hc hR hexp hK hcut
  simp only [measureReal_def, hz, ENNReal.toReal_zero] at h
  norm_num at h

end SqrtDiffusion.Posterior
