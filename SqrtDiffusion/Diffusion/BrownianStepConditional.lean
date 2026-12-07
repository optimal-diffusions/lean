import SqrtDiffusion.Diffusion.BrownianPredictableGaussianStep
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Actual prefix conditional mass of a normalized predictable Gaussian step

Integrability precedes conditional expectation. Every test set belongs to the
full raw prefix sigma algebra, including arbitrary initial labels.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
variable (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
variable {s t : Icc a b} (hst : s≤t) (lambda : ℝ)
variable (theta : H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : Measurable[brownianHistoryFiltration hab s] theta)
include hst htheta

theorem brownianHistory_step_mass :
    Integrable (brownianStepExponential s t lambda theta) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,brownianStepExponential s t lambda theta ω ∂μ.prod (vectorPathLaw hab ι))=1 := by
  simpa only [one_mul,integral_const,probReal_univ,smul_eq_mul] using
    brownianHistory_weighted_step hab μ hst lambda theta (fun _=>1) htheta measurable_const (integrable_const 1)

/-- The step is measurable at its actual right endpoint in the original filtration. -/
theorem measurable_brownianStepExponential_at :
    Measurable[brownianHistoryFiltration hab t] (brownianStepExponential s t lambda theta) := by
  have htheta' : Measurable[brownianHistoryFiltration hab t] theta :=
    htheta.mono ((brownianHistoryFiltration hab).mono hst) le_rfl
  have hinc : Measurable[brownianHistoryFiltration hab t] (brownianIncrement (H := H) (ι := ι) s t) :=
    (measurable_brownianValue_at hab le_rfl).sub (measurable_brownianValue_at hab hst)
  unfold brownianStepExponential
  fun_prop

/-- Conditional normalization uses all raw prefix events, not just the Brownian natural past. -/
theorem condExp_brownianStepExponential :
    (μ.prod (vectorPathLaw hab ι))[brownianStepExponential s t lambda theta | brownianHistoryFiltration hab s]
      =ᵐ[μ.prod (vectorPathLaw hab ι)] fun _ => (1:ℝ) := by
  have hi := (brownianHistory_step_mass hab μ hst lambda theta htheta).1
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((brownianHistoryFiltration hab).le s) hi
  · intro A hA hfin
    exact (integrable_const 1).integrableOn
  · intro A hA hfin
    have hAm : MeasurableSet A := (brownianHistoryFiltration hab).le s A hA
    let f : H × VectorPath a b ι → ℝ := A.indicator (fun _=>1)
    have hf : Measurable[brownianHistoryFiltration hab s] f := measurable_const.indicator hA
    have hfi : Integrable f (μ.prod (vectorPathLaw hab ι)) := (integrable_const 1).indicator hAm
    have hw := (brownianHistory_weighted_step hab μ hst lambda theta f htheta hf hfi).2
    have he : (fun ω => f ω*brownianStepExponential s t lambda theta ω)=
        A.indicator (brownianStepExponential s t lambda theta) := by
      funext ω
      by_cases hω : ω∈A <;> simp [f,hω]
    rw [he,integral_indicator hAm] at hw
    change (∫ ω in A,brownianStepExponential s t lambda theta ω ∂μ.prod (vectorPathLaw hab ι))=
      ∫ ω,A.indicator (fun _=>1) ω ∂μ.prod (vectorPathLaw hab ι) at hw
    rw [integral_indicator hAm] at hw
    exact hw.symm
  · exact stronglyMeasurable_const.aestronglyMeasurable

end SqrtDiffusion.Diffusion
