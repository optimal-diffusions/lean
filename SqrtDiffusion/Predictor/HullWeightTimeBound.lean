import SqrtDiffusion.Predictor.HullGeometry

/-! # The actual total hull weight retains the distance from the starting time -/
noncomputable section
namespace SqrtDiffusion.Predictor

theorem norm_hullTotalWeight_le_time_third {s h : ℝ} (hh : 0<h) {u : ℂ}
    (hu : ‖u-(s:ℂ)‖≤2001/2000*h) :
    ‖hullTotalWeight s h u‖≤‖u-(s:ℂ)‖/(3*h) := by
  have hD := exp_six_mul_sub_one_pos hh
  have he : Complex.exp (u-(s:ℂ))^2-1 = Complex.exp (2*(u-(s:ℂ)))-1 := by
    rw [show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.exp_nat_mul]
  have hnum := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (2*(u-(s:ℂ))) 1
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one] at hnum
  have hm : ‖2*(u-(s:ℂ))‖=2*‖u-(s:ℂ)‖ := by simp
  rw [hm] at hnum
  have hlin := exp_sub_one_le_div_mul (y := 2*‖u-(s:ℂ)‖) (y₀ := 6*h)
    (by positivity) (by positivity) (by linarith)
  have hfrac : 2*‖u-(s:ℂ)‖/(6*h)=‖u-(s:ℂ)‖/(3*h) := by ring
  rw [hfrac] at hlin
  unfold hullTotalWeight hullScale hullLookAhead
  rw [exp_three_sq_sub_one,he,norm_div,Complex.norm_real,Real.norm_of_nonneg hD.le,
    div_le_iff₀ hD]
  exact hnum.trans hlin

theorem norm_hullTotalWeight_le_time {s h : ℝ} (hh : 0<h) {u : ℂ}
    (hu : ‖u-(s:ℂ)‖≤2001/2000*h) :
    ‖hullTotalWeight s h u‖≤2*‖u-(s:ℂ)‖/h := by
  apply (norm_hullTotalWeight_le_time_third hh hu).trans
  rw [div_le_div_iff₀ (by positivity : 0<3*h) hh]
  nlinarith [norm_nonneg (u-(s:ℂ))]

end SqrtDiffusion.Predictor
