import SqrtDiffusion.Predictor.PicardJacobian

noncomputable section
namespace SqrtDiffusion.Predictor

/-- Scalar simplification of the exact operator recurrence constant. -/
theorem picard_operator_constant_le_simple {h Λop Lop : ℝ}
    (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2) (hΛop : 0 ≤ Λop) (hLop : 0 ≤ Lop)
    (hκ : Λop * h * Lop ≤ 1 / 4) :
    ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) /
      (1 - Λop * h * Lop) ≤ 8 / 3 * h * Lop + 4 * (Λop * h * Lop) := by
  have hκ0 : 0 ≤ Λop * h * Lop := mul_nonneg (mul_nonneg hΛop hh) hLop
  have hpos : 0 < 1 - Λop * h * Lop := by linarith
  have he := exp_le_one_add_two_mul hh hh2
  rw [div_le_iff₀ hpos]
  have hc : (Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h) ≤
      2 * h * Lop + 3 * (Λop * h * Lop) := by
    have : (Real.exp h - 1) * Lop ≤ 2 * h * Lop := by gcongr; linarith
    have : Λop * h * Lop * (1 + Real.exp h) ≤ Λop * h * Lop * 3 := by
      gcongr; linarith
    linarith
  have hhL : 0 ≤ h * Lop := mul_nonneg hh hLop
  nlinarith

/-- The convenient small-step scalar margin implies the exact Frobenius margin. -/
theorem picard_frobenius_margin_of_simple {h Λop Lop ΛF LF : ℝ}
    (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2)
    (hΛop : 0 ≤ Λop) (hLop : 0 ≤ Lop) (hΛF : 0 ≤ ΛF) (hLF : 0 ≤ LF)
    (hκ : Λop * h * Lop ≤ 1 / 4)
    (hmargin : ΛF * h * LF * (3 + 8 / 3 * h * Lop + 4 * (Λop * h * Lop)) ≤ 1 / 2) :
    ΛF * h * LF *
      (1 + ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) /
        (1 - Λop * h * Lop) + Real.exp h) ≤ 1 / 2 := by
  apply le_trans _ hmargin
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hΛF hh) hLF)
  have hD := picard_operator_constant_le_simple hh hh2 hΛop hLop hκ
  have he := exp_le_one_add_two_mul hh hh2
  linarith

end SqrtDiffusion.Predictor
