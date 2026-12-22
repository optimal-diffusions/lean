import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharper pre-rounding constants for the source single-block TV rate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem geometric_remainder_le_one_seventh {q : ℝ} (hq : 0≤q) (hq8 : q≤1/8) (n : ℕ) :
    q^(n+1)/(1-q)≤(1/7:ℝ)*(1/2:ℝ)^n := by
  have hden : 0<1-q := by linarith only [hq8]
  apply (div_le_iff₀ hden).2
  have hp := pow_le_pow_left₀ hq (hq8.trans (by norm_num : (1/8:ℝ)≤1/2)) n
  have hpower : 0≤(1/2:ℝ)^n := by positivity
  have hprod := mul_le_mul hp hq8 hq (by positivity : 0≤(1/2:ℝ)^n)
  rw [pow_succ]
  nlinarith only [hprod,mul_le_mul_of_nonneg_left hq8 hpower]

theorem parametrix_tail_square (n : ℕ) :
    ((1/7:ℝ)*(1/2:ℝ)^n)^2=(1/49:ℝ)*(1/4:ℝ)^n := by
  rw [mul_pow,← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

theorem parametrix_clipping_power (n : ℕ) :
    (2:ℝ)^(-(2*((n:ℝ)+1))-2)=(1/16:ℝ)*(1/4:ℝ)^n := by
  rw [show -(2*((n:ℝ)+1))-2=(-4:ℝ)+(-2)*(n:ℝ) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  norm_num [Real.rpow_neg]

end SqrtDiffusion.CurrentUpper
