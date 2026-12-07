import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood

/-! # Genuine exponential Jensen comparison for a Gaussian mixture

This fixed-data signal estimate proves the source mixture lower bound with
actual integrability and centering. Conditional channel densities and retained
joint-history application are separate consumers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

def mixtureComparisonExponent (a : ℝ) (g δ : E) (U : Ω → E) (ω : Ω) : ℝ :=
  Real.sqrt a * ⟪g, U ω - δ⟫ - a * ‖U ω - δ‖ ^ 2 / 2

theorem integrable_mixtureComparisonExponent (a : ℝ) (g δ : E) (U : Ω → E)
    (hU : MemLp U 2 ν) : Integrable (mixtureComparisonExponent a g δ U) ν := by
  have hi := (hU.sub (memLp_const δ)).integrable (by norm_num)
  have hi2 := (hU.sub (memLp_const δ)).integrable_norm_pow'
  exact ((hi.const_inner g).const_mul (Real.sqrt a)).sub ((hi2.const_mul a).div_const 2)

theorem integrable_exp_mixtureComparisonExponent (a : ℝ) (ha : 0 < a)
    (g δ : E) (U : Ω → E) (hU : Measurable U) :
    Integrable (fun ω => Real.exp (mixtureComparisonExponent a g δ U ω)) ν := by
  have he (ω : Ω) : Real.exp (mixtureComparisonExponent a g δ U ω) =
      Posterior.gaussianExponential (Real.sqrt a) g (U ω - δ) := by
    unfold mixtureComparisonExponent Posterior.gaussianExponential
    rw [Real.sq_sqrt ha.le, real_inner_comm (U ω - δ) g]
  simpa only [he] using Posterior.integrable_unbounded_gaussianExponential_section
    (Real.sqrt a) g (fun ω => U ω - δ) (hU.sub measurable_const)

theorem integral_norm_sub_sq_of_centered (δ : E) (U : Ω → E)
    (hU : MemLp U 2 ν) (hcenter : ∫ ω, U ω ∂ν = 0) :
    (∫ ω, ‖U ω - δ‖ ^ 2 ∂ν) = ‖δ‖ ^ 2 + ∫ ω, ‖U ω‖ ^ 2 ∂ν := by
  have hi := hU.integrable (by norm_num)
  have hcross := (hi.inner_const δ).const_mul (2 : ℝ)
  simp_rw [norm_sub_sq_real]
  rw [integral_add (f := fun ω => ‖U ω‖ ^ 2 - 2 * ⟪U ω, δ⟫)
    (g := fun _ => ‖δ‖ ^ 2) (hU.integrable_norm_pow'.sub hcross) (integrable_const _),
    integral_sub (f := fun ω => ‖U ω‖ ^ 2) (g := fun ω => 2 * ⟪U ω, δ⟫)
      hU.integrable_norm_pow' hcross, integral_const_mul]
  have he (ω : Ω) : ⟪U ω, δ⟫ = ⟪δ, U ω⟫ := real_inner_comm _ _
  simp_rw [he]
  rw [integral_inner hi, hcenter]
  simp
  ring

theorem integral_mixtureComparisonExponent (a : ℝ) (g δ : E) (U : Ω → E)
    (hU : MemLp U 2 ν) (hcenter : ∫ ω, U ω ∂ν = 0) :
    (∫ ω, mixtureComparisonExponent a g δ U ω ∂ν) =
      -Real.sqrt a * ⟪g, δ⟫ - a / 2 * (‖δ‖ ^ 2 + ∫ ω, ‖U ω‖ ^ 2 ∂ν) := by
  have hi := hU.integrable (by norm_num)
  have hdiff := hi.sub (integrable_const δ)
  change Integrable (fun ω => U ω - δ) ν at hdiff
  have hi2 : Integrable (fun ω => ‖U ω - δ‖ ^ 2) ν :=
    (hU.sub (memLp_const δ)).integrable_norm_pow'
  unfold mixtureComparisonExponent
  rw [integral_sub (f := fun ω => Real.sqrt a * ⟪g, U ω - δ⟫)
    (g := fun ω => a * ‖U ω - δ‖ ^ 2 / 2) ((hdiff.const_inner g).const_mul _)
    ((hi2.const_mul a).div_const 2),
    integral_const_mul, integral_div, integral_const_mul,
    integral_inner hdiff, integral_sub hi (integrable_const δ), hcenter,
    integral_norm_sub_sq_of_centered ν δ U hU hcenter]
  simp
  ring

/-- Actual mixture expectation is bounded below by the exponential of its actual polynomial mean. -/
theorem gaussian_mixture_jensen_lower (a : ℝ) (ha : 0 < a) (g δ : E) (U : Ω → E)
    (hUmeas : Measurable U) (hU : MemLp U 2 ν) (hcenter : ∫ ω, U ω ∂ν = 0) :
    Real.exp (-Real.sqrt a * ⟪g, δ⟫ - a / 2 * (‖δ‖ ^ 2 + ∫ ω, ‖U ω‖ ^ 2 ∂ν)) ≤
      ∫ ω, Real.exp (mixtureComparisonExponent a g δ U ω) ∂ν := by
  have h := Posterior.exp_integral_le_integral_exp_real (mixtureComparisonExponent a g δ U)
    (integrable_mixtureComparisonExponent ν a g δ U hU)
    (integrable_exp_mixtureComparisonExponent ν a ha g δ U hUmeas)
  rwa [integral_mixtureComparisonExponent ν a g δ U hU hcenter] at h

theorem mixtureComparison_partition_pos (a : ℝ) (ha : 0 < a) (g δ : E) (U : Ω → E)
    (hUmeas : Measurable U) (hU : MemLp U 2 ν) (hcenter : ∫ ω, U ω ∂ν = 0) :
    0 < ∫ ω, Real.exp (mixtureComparisonExponent a g δ U ω) ∂ν :=
  (Real.exp_pos _).trans_le (gaussian_mixture_jensen_lower ν a ha g δ U hUmeas hU hcenter)

end SqrtDiffusion.Oracle
