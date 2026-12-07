import SqrtDiffusion.November.OccupationNoiseRatio
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The moment generating function under the original posterior is exactly
the noisier-to-original Gaussian normalizer ratio. -/
theorem occupation_ratio_posterior_exponential (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (ε s u : ℝ) (hs : 0<s) (hprec : s^2=1-ε) (z : E) :
    (∫ x, exp ((ε/2)*‖z-exp u • x‖^2) ∂posterior π₀ u z)=occupationNoiseRatio π₀ s u z := by
  rw [posterior_integral_eq_normalized]
  simp only [smul_eq_mul]
  have eq x : quadraticWeight (exp u) z x * exp ((ε/2)*‖z-exp u • x‖^2) =
      quadraticWeight (exp (u+log s)) (s • z) x := by
    rw [occupation_tilt_weight s u hs,quadraticWeight,←exp_add,hprec]
    congr 1
    ring
  simp_rw [eq]
  change (normalizer π₀ u z)⁻¹*normalizer π₀ (u+log s) (s • z)=_
  rw [occupationNoiseRatio,div_eq_inv_mul]

theorem occupation_potential_le_half_trace (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (ε s u : ℝ) (hs : 0<s) (hε : 0<ε) (hprec : s^2=1-ε) (z : E) :
    occupationPotential π₀ ε s u z ≤ operatorTrace (posteriorCovariance π₀ u z)/2 := by
  let f := fun x : E ↦ (ε/2)*‖z-exp u • x‖^2
  let ν := posterior π₀ u z
  let R := occupationNoiseRatio π₀ s u z
  have hr : 0<R := div_pos (normalizer_pos π₀ _ _) (normalizer_pos π₀ _ _)
  have eq : (∫ x, exp (f x) ∂ν)=R := occupation_ratio_posterior_exponential π₀ ε s u hs hprec z
  have fi : Integrable f ν := (integrable_posterior_noise_pow π₀ u z 2).const_mul _
  have fe : Integrable (exp ∘ f) ν := Integrable.of_integral_ne_zero (eq.trans_ne hr.ne')
  have j := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (ae_of_all ν fun x ↦ mem_univ (f x)) fi fe
  rw [eq,←le_log_iff_exp_le hr] at j
  dsimp only [f,ν] at j
  rw [integral_const_mul,integral_posterior_noise_sq] at j
  rw [show occupationPotential π₀ ε s u z =
    operatorTrace (posteriorCovariance π₀ u z)+(2:ℝ)⁻¹*‖z-posteriorMean π₀ u z‖^2-ε⁻¹*log R from by
    simp only [occupationPotential,R,occupationNoiseRatio,log_div (normalizer_pos π₀ _ _).ne' (normalizer_pos π₀ _ _).ne']]
  have bound := mul_le_mul_of_nonneg_left j (inv_nonneg.mpr hε.le)
  calc
    _ ≤ operatorTrace (posteriorCovariance π₀ u z)+(2:ℝ)⁻¹*‖z-posteriorMean π₀ u z‖^2-
        ε⁻¹*((ε/2)*(operatorTrace (posteriorCovariance π₀ u z)+‖z-posteriorMean π₀ u z‖^2)) := by linarith
    _ = _ := by field_simp;ring

end SqrtDiffusion.November
