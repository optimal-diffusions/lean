import DiffusionLower.Revision20261203.PreprocessingWrappedPhysicalMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! Linear (rather than exponentially loose) second moment from the
actual lattice Gaussian exponential-moment identity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3200000
variable {m n : ℕ}

theorem true_second_moment_from_log_exp_moment (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    (p : Euc m) {a B : ℝ} (ha : 0<a)
    (hB : (∫⁻ x, ENNReal.ofReal (exp (a*‖x-p‖^2)) ∂μ) ≤ ENNReal.ofReal (exp B)) :
    MemLp (fun x => x-p) 2 μ ∧ ∫ x, ‖x-p‖^2 ∂μ ≤ B/a := by
  let f := fun x : Euc m => a*‖x-p‖^2
  have hf : Measurable f := by unfold f; fun_prop
  have hf0 (x : Euc m) : 0≤f x := mul_nonneg ha.le (sq_nonneg _)
  have hInt : Integrable (fun x => exp (f x)) μ := by
    constructor
    · exact (continuous_exp.measurable.comp hf).aestronglyMeasurable
    · apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => exp_nonneg _))).2
      exact hB.trans_lt ENNReal.ofReal_lt_top
  have hF : Integrable f μ := by
    apply hInt.mono' hf.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x)]
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (add_one_le_exp _)
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun x => mem_univ (f x))) hF hInt
  have hLift : (∫ x, exp (f x) ∂μ)≤exp B := by
    have H := hB
    change (∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ)≤_ at H
    rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _ => exp_nonneg _))] at H
    exact (ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)).1 H
  have hM : ∫ x, f x ∂μ≤B := exp_le_exp.1 (hJ.trans hLift)
  have hSq : Integrable (fun x : Euc m => ‖x-p‖^2) μ := by
    have h := hF.const_mul a⁻¹
    convert h using 1
    funext x
    unfold f
    field_simp [ha.ne']
  refine ⟨(memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hSq,?_⟩
  apply (le_div_iff₀ ha).2
  simpa only [f,integral_const_mul,mul_comm] using hM

theorem wrapped_periodicPayload_moment_bound
    (U : Fin n → Euc m) (hn : 0<n) {ell : ℝ} (hl : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    let C := 4*(s:ℝ)*log (sqrt 2 * wrappedScalarUpper ell (2*s)/wrappedScalarLower ell s)
    MemLp id 2 (periodicPayload U ell s) ∧
      (∫ x, ‖x‖^2 ∂periodicPayload U ell s)≤C*m := by
  intro C
  let P := periodicPayload U ell (s:ℝ)
  let Z := empiricalWrappedKernel U ell (s:ℝ) 0
  let M := empiricalWrappedKernel U ell (2*s) 0
  let U₀ := wrappedScalarUpper ell (2*s)
  let L₀ := wrappedScalarLower ell s
  have hs' : 0<(s:ℝ) := NNReal.coe_pos.2 hs
  have hL₀ : 0<L₀ := wrappedScalarLower_pos hl hs
  have hU₀ : 0<U₀ := by unfold U₀ wrappedScalarUpper; positivity
  have hZ := empirical_wrapped_ne_top hl hs hn (U:=U) (0:Euc m)
  change Z≠∞ at hZ
  have hM : M≠∞ := by
    change empiricalWrappedKernel U ell ((2*s:ℝ≥0):ℝ) 0≠∞
    exact empirical_wrapped_ne_top hl (by positivity : 0<2*s) hn _
  have hL := wrapped_true_word_average_lower U hn hl hs 0
  change L₀^m≤Z.toReal at hL
  have hZ0 : Z≠0 := by
    intro H
    rw [H,ENNReal.toReal_zero] at hL
    exact (pow_pos hL₀ _).not_ge hL
  let _ : IsProbabilityMeasure P := periodicPayload_probability U ell (s:ℝ) hZ0 hZ
  have hU := (wrapped_empirical_word_norm_and_derivative U hn hl (show 0<2*s by positivity) 0).1
  change M.toReal≤U₀^m at hU
  have hE := wrapped_true_probability_exponential_moment_exact U ell hs'
  let B := log (sqrt 2*U₀/L₀)*(m:ℝ)
  have hBase : 0<sqrt 2*U₀/L₀ := by positivity
  have hRatio : M.toReal/Z.toReal≤(U₀/L₀)^m := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right hU (ENNReal.toReal_nonneg : 0≤Z.toReal)).trans
      (div_le_div_of_nonneg_left (pow_nonneg hU₀.le _) (pow_pos hL₀ _) hL)
  have hBound : (∫⁻ x, ENNReal.ofReal (exp ((4*(s:ℝ))⁻¹*‖x-(0:Euc m)‖^2)) ∂P)≤
      ENNReal.ofReal (exp B) := by
    simp only [sub_zero,← div_eq_mul_inv, mul_comm ((4*(s:ℝ))⁻¹)] at *
    rw [hE]
    change ENNReal.ofReal (2^((m:ℝ)/2))*(M/Z)≤_
    rw [← ENNReal.ofReal_toReal hM,← ENNReal.ofReal_toReal hZ,
      ←ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZ),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hB' : exp B=((sqrt 2)* (U₀/L₀))^m := by
      unfold B
      rw [mul_comm (log _),exp_nat_mul,exp_log hBase,div_eq_mul_inv,mul_assoc]
      rfl
    have hS : (2:ℝ)^((m:ℝ)/2)=(sqrt 2)^m := by
      rw [sqrt_eq_rpow,←rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
      congr 1
      ring
    rw [hB',hS,mul_pow]
    exact mul_le_mul_of_nonneg_left hRatio (pow_nonneg (sqrt_nonneg _) _)
  have h := true_second_moment_from_log_exp_moment P (0:Euc m) (inv_pos.2 (by positivity : 0<4*(s:ℝ))) hBound
  simp only [sub_zero] at h
  constructor
  · change MemLp (fun x => x) 2 P
    exact h.1
  · change ∫ x, ‖x‖^2 ∂P ≤ C*m
    apply h.2.trans_eq
    simp only [div_inv_eq_mul]
    unfold B C U₀ L₀
    ring

end
end DiffusionLower.Revision20261203
