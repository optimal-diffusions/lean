import SqrtDiffusion.November.OccupationPotentialSmooth
import SqrtDiffusion.November.ForwardGaussianEnergy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def occupationNoiseRatio (π₀ : Measure E) (s u : ℝ) (z : E) : ℝ :=
  normalizer π₀ (u+log s) (s • z)/normalizer π₀ u z

theorem measurable_occupationNoiseRatio (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) :
    Measurable (fun p : ℝ × E ↦ occupationNoiseRatio π₀ s p.1 p.2) := by
  unfold occupationNoiseRatio
  have m : Measurable (fun p : ℝ × E ↦ (p.1+log s,s • p.2)) := by fun_prop
  exact ((measurable_normalizer π₀).comp m).div (measurable_normalizer π₀)

theorem one_le_occupationNoiseRatio (π₀ : Measure E) [IsProbabilityMeasure π₀] (s u : ℝ)
    (hs : 0<s) (hs1 : s≤1) (z : E) : 1≤occupationNoiseRatio π₀ s u z := by
  apply (one_le_div (normalizer_pos π₀ u z)).mpr
  apply integral_mono (integrable_quadraticWeight π₀ _ _) (integrable_quadraticWeight π₀ _ _)
  intro x
  rw [occupation_tilt_weight s u hs]
  unfold quadraticWeight
  apply exp_le_exp.mpr
  have sq : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr sq) (sq_nonneg ‖z-exp u • x‖)]

/-- Scaling the output density transfers tilted residual observables exactly. -/
theorem occupation_ratio_change_precision (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s u : ℝ) (hs : 0<s) (f : E → ℝ) :
    (∫ z, occupationNoiseRatio π₀ s u z*f (s • z) ∂outputLaw π₀ u) =
      (s^(Module.finrank ℝ E))⁻¹ * ∫ y, f y ∂outputLaw π₀ (u+log s) := by
  rw [outputLaw_integral_normalizer,outputLaw_integral_normalizer]
  have h (z : E) : normalizer π₀ u z * (occupationNoiseRatio π₀ s u z * f (s • z)) =
      (fun y ↦ normalizer π₀ (u+log s) y * f y) (s • z) := by
    dsimp only [occupationNoiseRatio]
    field_simp [(normalizer_pos π₀ u z).ne']
  simp_rw [h]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y : E ↦ normalizer π₀ (u+log s) y*f y) s (hR := hs.le),smul_eq_mul,mul_left_comm]

theorem occupation_ratio_integral (π₀ : Measure E) [IsProbabilityMeasure π₀] (s u : ℝ) (hs : 0<s) :
    (∫ z, occupationNoiseRatio π₀ s u z ∂outputLaw π₀ u)=(s^(Module.finrank ℝ E))⁻¹ := by
  simpa using occupation_ratio_change_precision π₀ s u hs (fun _ ↦ 1)

/-- A physical second-moment majorant for V. Its dimension-dependent integral
serves only for absolute integrability in the forward product identity. -/
theorem occupationPotential_sq_le_noise (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (ε s u : ℝ) (hs : 0<s) (hs1 : s≤1) (z : E) :
    (occupationPotential π₀ ε s u z)^2 ≤
      2*posteriorNoisePower π₀ 4 u z+4*(ε⁻¹)^2*occupationNoiseRatio π₀ s u z := by
  let r := z-posteriorMean π₀ u z
  let H := operatorTrace (posteriorCovariance π₀ u z)
  let R := occupationNoiseRatio π₀ s u z
  have kg : 1≤R := one_le_occupationNoiseRatio π₀ s u hs hs1 z
  have hg := log_nonneg kg
  have hlog := quadratic_le_exp_of_nonneg hg
  rw [exp_log (by linarith : 0<R)] at hlog
  have a : H+(2:ℝ)⁻¹*‖r‖^2 ≤ posteriorNoisePower π₀ 2 u z := by
    rw [posteriorNoisePower,integral_posterior_noise_sq]
    dsimp only [H,r]; linarith [sq_nonneg ‖z-posteriorMean π₀ u z‖]
  have m : MemLp (fun x ↦ ‖z-exp u • x‖^2) 2 (posterior π₀ u z) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [←pow_mul] using integrable_posterior_noise_pow π₀ u z 4
  have q := sq_integral_le_integral_sq _ m
  simp only [←pow_mul] at q
  have sq : (H+(2:ℝ)⁻¹*‖r‖^2)^2 ≤ posteriorNoisePower π₀ 4 u z :=
    (pow_le_pow_left₀ (add_nonneg (trace_posteriorCovariance_nonneg π₀ u z) (by positivity)) a 2).trans q
  have val : occupationPotential π₀ ε s u z=H+(2:ℝ)⁻¹*‖r‖^2-ε⁻¹*log R := by
    simp only [occupationPotential,R,occupationNoiseRatio,log_div (normalizer_pos π₀ _ _).ne'
      (normalizer_pos π₀ _ _).ne',H,r]
  rw [val]
  have b : (ε⁻¹*log R)^2≤2*(ε⁻¹)^2*R := by
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (show (log R)^2≤2*R by linarith) (sq_nonneg ε⁻¹)]
  nlinarith only [sq,b,sq_nonneg (H+(2:ℝ)⁻¹*‖r‖^2+ε⁻¹*log R)]

end SqrtDiffusion.November
