import SqrtDiffusion.Simulation.DriftCoefficientBounds

/-! # Summable numeric tails of the actual bounded-drift coefficients

These are coefficient bounds. They do not identify a diffusion density or
assert interchange with any infinite heat-correction integral.
-/
noncomputable section
open scoped ENNReal
namespace SqrtDiffusion.Simulation

/-- The actual real coefficient series is summable at the proved local scale. -/
theorem summable_driftMomentCoefficient {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) :
    Summable (fun n => driftMomentCoefficient n h β p) :=
  Summable.of_nonneg_of_le (fun n => driftMomentCoefficient_nonneg n hh hβ)
    (fun n => driftMomentCoefficient_le_geometric hh hβ hp hsmall n)
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1))

/-- The literal omitted orders start at m+1, including m=0. -/
theorem tsum_driftMomentCoefficient_tail_le {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (m : ℕ) :
    (∑' n : ℕ, driftMomentCoefficient (n+(m+1)) h β p) ≤
      (1/8:ℝ)^(m+1)/(1-1/8) := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ => driftMomentCoefficient n h β p) (m+1)).mpr (summable_driftMomentCoefficient hh hβ hp hsmall)
  have hg := (summable_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1)).mul_right ((1/8:ℝ)^(m+1))
  calc
    _ ≤ ∑' n : ℕ, (1/8:ℝ)^n*(1/8:ℝ)^(m+1) :=
      hs.tsum_le_tsum (fun n => by simpa only [pow_add] using
        driftMomentCoefficient_le_geometric hh hβ hp hsmall (n+(m+1))) hg
    _ = _ := by
      rw [tsum_mul_right,tsum_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1)]
      ring

/-- A source-sized geometric tail, derived from the sharper actual bound. -/
theorem tsum_driftMomentCoefficient_tail_le_half_pow {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (m : ℕ) :
    (∑' n : ℕ, driftMomentCoefficient (n+(m+1)) h β p) ≤ (1/2:ℝ)^m := by
  apply (tsum_driftMomentCoefficient_tail_le hh hβ hp hsmall m).trans
  calc
    (1/8:ℝ)^(m+1)/(1-1/8) = (1/7:ℝ)*(1/8:ℝ)^m := by rw [pow_succ]; ring
    _ ≤ (1/8:ℝ)^m := mul_le_of_le_one_left (by positivity) (by norm_num)
    _ ≤ (1/2:ℝ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- The nonnegative integral form is finite and agrees with the real series. -/
theorem tsum_ofReal_driftMomentCoefficient_tail_le {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (m : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (driftMomentCoefficient (n+(m+1)) h β p)) ≤
      ENNReal.ofReal ((1/8:ℝ)^(m+1)/(1-1/8)) := by
  have hs : Summable (fun n : ℕ => driftMomentCoefficient (n+(m+1)) h β p) :=
    (summable_nat_add_iff (f := fun n : ℕ => driftMomentCoefficient n h β p) (m+1)).mpr (summable_driftMomentCoefficient hh hβ hp hsmall)
  have he := ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ => driftMomentCoefficient_nonneg (p := p) (n+(m+1)) hh hβ) hs
  rw [← he]
  exact ENNReal.ofReal_le_ofReal (tsum_driftMomentCoefficient_tail_le hh hβ hp hsmall m)

end SqrtDiffusion.Simulation
