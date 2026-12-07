import SqrtDiffusion.November.OccupationPotentialUpper
import SqrtDiffusion.Channel.PosteriorThetaConditional
import SqrtDiffusion.November.PhysicalScaledOccupationDrift

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Centered Gaussian likelihood exponent at the fixed precision loss 1/64. -/
def rebuiltChi (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z x : E) : ℝ :=
  (‖posteriorFluctuation π₀ u z x‖^2/2 - ⟪z-posteriorMean π₀ u z,posteriorFluctuation π₀ u z x⟫_ℝ)/64

theorem rebuilt_chi_residual (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z x : E) :
    rebuiltChi π₀ u z x + ‖z-posteriorMean π₀ u z‖^2/128 = ‖z-exp u • x‖^2/128 := by
  have eq : z-exp u • x=(z-posteriorMean π₀ u z)-posteriorFluctuation π₀ u z x := by
    unfold posteriorFluctuation
    abel
  rw [eq,norm_sub_sq_real (z-posteriorMean π₀ u z) (posteriorFluctuation π₀ u z x),rebuiltChi]
  ring

/-- Exact normalized change of posterior for every real observable. -/
theorem rebuilt_tilt_integral (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s : ℝ} (hs : 0<s) (prec : s^2=1-(1/64:ℝ)) (u : ℝ) (z : E) (f : E → ℝ) :
    let ν := posterior π₀ u z
    let ν' := posterior π₀ (u+log s) (s • z)
    let L := exp (-‖z-posteriorMean π₀ u z‖^2/128)*occupationNoiseRatio π₀ s u z
    (∫ x,exp (rebuiltChi π₀ u z x)*f x ∂ν) = L*∫ x,f x ∂ν' := by
  intro ν ν' L
  let c := -‖z-posteriorMean π₀ u z‖^2/128
  have ker x : quadraticWeight (exp u) z x * exp (rebuiltChi π₀ u z x) =
      exp c * quadraticWeight (exp (u+log s)) (s • z) x := by
    rw [occupation_tilt_weight s u hs,quadraticWeight,←exp_add,←exp_add,prec]
    apply congrArg exp
    dsimp only [c]
    linarith only [rebuilt_chi_residual π₀ u z x]
  rw [posterior_integral_eq_normalized,posterior_integral_eq_normalized]
  simp only [smul_eq_mul]
  have pt x : quadraticWeight (exp u) z x*(exp (rebuiltChi π₀ u z x)*f x) =
      exp c*(quadraticWeight (exp (u+log s)) (s • z) x*f x) := by rw [←mul_assoc,ker,mul_assoc]
  simp_rw [pt]
  rw [integral_const_mul]
  dsimp only [L,occupationNoiseRatio,c]
  field_simp [(normalizer_pos π₀ _ _).ne']

theorem rebuilt_tilt_potential (π₀ : Measure E) [IsProbabilityMeasure π₀] (s u : ℝ) (z : E) :
    let L := exp (-‖z-posteriorMean π₀ u z‖^2/128)*occupationNoiseRatio π₀ s u z
    occupationPotential π₀ (1/64) s u z = operatorTrace (posteriorCovariance π₀ u z)-64*log L := by
  intro L
  dsimp only [L,occupationNoiseRatio,occupationPotential]
  rw [log_mul (exp_pos _).ne' (div_pos (normalizer_pos π₀ _ _) (normalizer_pos π₀ _ _)).ne',
    log_div (normalizer_pos π₀ _ _).ne' (normalizer_pos π₀ _ _).ne',log_exp]
  ring

end SqrtDiffusion.November
