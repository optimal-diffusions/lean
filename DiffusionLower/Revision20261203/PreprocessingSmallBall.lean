import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact high-dimensional small-ball geometry for the capped
Gauss-measurement argument. We use radius `M/64` rather than requiring a
Gaussian Lipschitz concentration theorem. -/

open MeasureTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

theorem l1_volume_le_weighted_exponential {k : ℕ} (hk : 0 < k)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    volume {x : Fin k → ℝ | ∑ i, |x i| ≤ r} ≤
      ENNReal.ofReal (exp (t*r)*(2/t)^k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hV := MeasureTheory.volume_sum_rpow_le (Fin k) (p:=1) le_rfl r
  have hTwo : Gamma 2=1 := by simp
  simp only [Real.rpow_one,Fintype.card_fin,div_one,one_add_one_eq_two,hTwo] at hV
  have hGamma : Gamma ((k:ℝ)+1)=(k.factorial:ℝ) := Real.Gamma_nat_eq_factorial k
  rw [hGamma,mul_one,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by positivity),
    ← mul_div_assoc,← mul_pow] at hV
  have hB := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (t*r)
    (show 0 ≤ t*r by positivity) k) (show 0 ≤ (2/t)^k by positivity)
  have hEq : (t*r)^k/(k.factorial:ℝ)*(2/t)^k = (r*2)^k/(k.factorial:ℝ) := by
    rw [div_mul_eq_mul_div,← mul_pow]
    congr 2
    field_simp
  rw [hEq] at hB
  rw [hV]
  exact ENNReal.ofReal_le_ofReal hB

/-- A marginal density dominated by `2^(M/2)` already gives an exponentially
small chance of reaching an `M/64` ball, whenever it carries at least three
quarters of the original coordinates. -/
theorem l1_dominated_small_ball {M k : ℕ} (hk : 0 < k) (hRank : 3*M ≤ 4*k)
    (μ : Measure (Fin k → ℝ))
    (hDensity : μ ≤ ENNReal.ofReal (exp ((M:ℝ)*log 2/2)) • volume) :
    μ {x : Fin k → ℝ | ∑ i, |x i| ≤ (M:ℝ)/64} ≤ ENNReal.ofReal (exp (-(M:ℝ)/16)) := by
  let S := {x : Fin k → ℝ | ∑ i, |x i| ≤ (M:ℝ)/64}
  have hr : (0:ℝ) ≤ (M:ℝ)/64 := by positivity
  have hV := l1_volume_le_weighted_exponential hk hr (by norm_num : (0:ℝ) < 4)
  have hLog : (1/2:ℝ) ≤ log 2 := by
    apply (le_log_iff_exp_le (by norm_num)).2
    have h : exp (1/2:ℝ)^2 < 2^2 := by
      rw [← exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (exp_nonneg _) (by norm_num) (by norm_num : 2 ≠ 0)).1 h |>.le
  apply (hDensity S).trans
  rw [Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul' le_rfl hV).trans ?_
  have hPow : (2/4:ℝ)^k = exp (-(k:ℝ)*log 2) := by
    rw [show -(k:ℝ)*log 2 = (k:ℝ)*(-log 2) by ring,exp_nat_mul,exp_neg,exp_log (by norm_num)]
    norm_num [one_div]
  rw [← ENNReal.ofReal_mul (exp_nonneg _),hPow,← exp_add,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hK : 3*(M:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast hRank
  have hK' : 3*(M:ℝ)/4 ≤ (k:ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_right hK' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h2 := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (M:ℝ)/4 from by positivity)
  nlinarith

end
end DiffusionLower.Revision20261203
