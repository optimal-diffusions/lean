import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Remaining scalar reserves at the actual selector's maximum probe. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_selector_bank_amp_at_confidence {rate B C L₀ : ℝ}
    (hrate : 0 < rate) (hB : 0 ≤ B)
    (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀) (hLarge : 2*B*96^2/rate^2 ≤ C) :
    Real.exp (-rate*(C*L₀))*Real.sqrt (2*(C*L₀)*B) ≤ 1/96 := by
  let k := C*L₀
  have h0 : 0 < k := mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hL₀)
  have hK : C ≤ k := by
    have h := mul_le_mul_of_nonneg_left hL₀ (zero_le_one.trans hC)
    simpa only [mul_one] using h
  have hI := (div_le_iff₀ (sq_pos_of_pos hrate)).mp (hLarge.trans hK)
  have hMul := mul_le_mul_of_nonneg_right hI h0.le
  have hRoot : Real.sqrt (2*k*B) ≤ rate*k/96 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*k*B)]
    nlinarith only [hMul]
  have hExp : rate*k ≤ Real.exp (rate*k) := by linarith only [Real.add_one_le_exp (rate*k)]
  change Real.exp (-rate*k)*Real.sqrt (2*k*B) ≤ _
  rw [show -rate*k = -(rate*k) by ring,Real.exp_neg]
  calc
    _ ≤ (Real.exp (rate*k))⁻¹*(rate*k/96) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ ≤ (Real.exp (rate*k))⁻¹*(Real.exp (rate*k)/96) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hExp (by norm_num)) (by positivity)
    _ = _ := by field_simp

end SqrtDiffusion.NovemberGridPadding.SinglePath
