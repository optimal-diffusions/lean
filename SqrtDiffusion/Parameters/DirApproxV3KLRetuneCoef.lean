import SqrtDiffusion.Parameters.DirApproxSchedData

/-! # The conditioning coefficient at a small exponent (`docs/implementation/T5-v3-kl-retune.md`, Section 2 (a), (c))

Explicit polynomial bounds on `conditioningRadiusCoefficient` and `conditioningPrecisionThreshold` at an exponent `c' ∈ (0, 1/2]`:
`C ≥ 4/(3c')` and `C ≤ 560/c'²` (`C₀ ≤ 2`, rate `1`), and `(1/(128 C))² ≤ thr`.  Used to retune the forward KL stage of the schedule
to a small `c₀` without new lower bounds on `C_{𝔏₁}` (the coefficients are absorbed by `K_l^{min}`).
-/

noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

theorem conditioningRawEnvelopeConstant_log_le {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    Real.log (conditioningRawEnvelopeConstant c) ≤ 129 / c := by
  unfold conditioningRawEnvelopeConstant
  have hu : 2 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : Real.sqrt (2 / c) ≤ 2 / c := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 4 ≤ 2 / c := by rw [le_div_iff₀ hc]; linarith
    nlinarith
  have h2 : 10 / Real.sqrt c ≤ 10 / c := by
    apply div_le_div_of_nonneg_left (by norm_num) hc
    rw [Real.le_sqrt hc.le]
    · nlinarith
    · exact hc.le
  have h3 : (30 : ℝ) ≤ 15 / c := by rw [le_div_iff₀ hc]; linarith
  have hQpos : 0 < Real.sqrt (2 / c) + 100 / c + 10 / Real.sqrt c + 30 := by positivity
  have hQ : Real.sqrt (2 / c) + 100 / c + 10 / Real.sqrt c + 30 ≤ 127 / c := by
    have : (127 : ℝ) / c = 2 / c + 100 / c + 10 / c + 15 / c := by ring
    rw [this]; linarith
  rw [Real.log_mul (Real.exp_pos _).ne' hQpos.ne', Real.log_exp]
  have := Real.log_le_sub_one_of_pos hQpos
  have e : (129 : ℝ) / c = 2 / c + 127 / c := by ring
  rw [e]; linarith

theorem conditioningPolynomialConstant_log_le {c : ℝ} (hc : 0 < c) :
    Real.log (conditioningPolynomialConstant c) ≤ 64 / c := by
  unfold conditioningPolynomialConstant
  have h32 : 4 * (16 / c) ^ 2 = (32 / c) ^ 2 := by ring
  rw [h32, Real.log_pow]
  have := Real.log_le_sub_one_of_pos (show 0 < 32 / c by positivity)
  push_cast
  have e : (64 : ℝ) / c = 2 * (32 / c) := by ring
  rw [e]; linarith

/-- `C ≤ 560/c'²` for `C₀ ≤ 2`, rate `1`, `c' ≤ 1/2`. -/
theorem conditioningRadiusCoefficient_le {c C₀ : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hC₀ : C₀ ≤ 2) :
    conditioningRadiusCoefficient c C₀ 1 ≤ 560 / c ^ 2 := by
  have hu : 2 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hr := conditioningRawEnvelopeConstant_log_le hc hc2
  have hp := conditioningPolynomialConstant_log_le hc
  have hc2' : (0 : ℝ) < c ^ 2 := by positivity
  have e1 : (1 : ℝ) ≤ 560 / c ^ 2 := by
    rw [le_div_iff₀ hc2']; nlinarith
  have e2 : C₀ ≤ 560 / c ^ 2 := by
    have : (2 : ℝ) ≤ 560 / c ^ 2 := by rw [le_div_iff₀ hc2']; nlinarith
    linarith
  have hA : C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
      max 0 (Real.log (conditioningPolynomialConstant c)) ≤ 194 / c := by
    have h129 : (0 : ℝ) ≤ 129 / c := by positivity
    have h64 : (0 : ℝ) ≤ 64 / c := by positivity
    have m1 : max 0 (Real.log (conditioningRawEnvelopeConstant c)) ≤ 129 / c := max_le h129 hr
    have m2 : max 0 (Real.log (conditioningPolynomialConstant c)) ≤ 64 / c := max_le h64 hp
    have h2 : (2 : ℝ) ≤ 1 / c := hu
    have e : (194 : ℝ) / c = 129 / c + 64 / c + 1 / c := by ring
    rw [e]; linarith
  have hB : max (C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
      max 0 (Real.log (conditioningPolynomialConstant c))) (max 1 (1 / 2)) ≤ 194 / c := by
    refine max_le hA (max_le ?_ ?_)
    · have : (1 : ℝ) ≤ 194 / c := by rw [le_div_iff₀ hc]; linarith
      exact this
    · have : (1 : ℝ) ≤ 194 / c := by rw [le_div_iff₀ hc]; linarith
      linarith
  have e3 : 8 / (3 * c) * (194 / c) ≤ 560 / c ^ 2 := by
    rw [show 8 / (3 * c) * (194 / c) = (1552 / 3) / c ^ 2 by field_simp; ring]
    exact div_le_div_of_nonneg_right (by norm_num) hc2'.le
  unfold conditioningRadiusCoefficient
  refine max_le e1 (max_le e2 ?_)
  calc 8 / (3 * c) * max (C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
        max 0 (Real.log (conditioningPolynomialConstant c))) (max 1 (1 / 2)) ≤ 8 / (3 * c) * (194 / c) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ _ := e3

/-- `C ≥ 4/(3c)`. -/
theorem conditioningRadiusCoefficient_ge {c C₀ : ℝ} (hc : 0 < c) :
    4 / (3 * c) ≤ conditioningRadiusCoefficient c C₀ 1 := by
  have h := (conditioningRadiusCoefficient_control (C₀ := C₀) (rate := 1) hc).2.2.2.2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `(1/(128 C))² ≤ thr(c, C)` for `C ≥ 4/(3c)`, `c ≤ 1/2`. -/
theorem conditioningPrecisionThreshold_ge {c C : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hC : 4 / (3 * c) ≤ C) :
    (1 / (128 * C)) ^ 2 ≤ conditioningPrecisionThreshold c C := by
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ 4 / (3 * c) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hC0 : 0 < C := by linarith
  have hq0 : 0 < 1 / (128 * C) := by positivity
  have hq1 : 1 / (128 * C) ≤ 1 / 128 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  unfold conditioningPrecisionThreshold
  refine le_min ?_ (le_min ?_ (le_min ?_ le_rfl))
  · nlinarith
  · -- (1/(128C))² ≤ c/32
    have h1 : 1 / (128 * C) ≤ 3 * c / 512 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hC (show (0:ℝ) ≤ 3 * c by positivity)
      have e : 3 * c * (4 / (3 * c)) = 4 := by field_simp
      nlinarith
    have h2 : (1 / (128 * C)) ^ 2 ≤ (3 * c / 512) ^ 2 := pow_le_pow_left₀ hq0.le h1 2
    nlinarith
  · -- (1/(128C))² ≤ 1/(192 C)
    have : (1 / (128 * C)) ^ 2 = 1 / (16384 * C ^ 2) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
end SqrtDiffusion.Parameters
