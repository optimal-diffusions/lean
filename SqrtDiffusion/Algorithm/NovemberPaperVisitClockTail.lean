import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact time and tail calibrations in the paper's executed cap. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

/-- The manuscript's initial and terminal time and its actual logarithm
give the complete scalar time and tail portion of the physical visit cap. -/
theorem paper_visit_clock_tail_from_inputs
    {d δ η ξ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hξ : 0 < ξ) (hξq : ξ < 1/4) :
    let a := -(1/2:ℝ)*Real.log (d/ξ^2)
    let b := -Real.log δ/2
    let U := b-a
    let L := Real.log (d/(η*Real.sqrt δ*ξ))
    2 ≤ 4*U ∧ a+U = b ∧ U ≤ L ∧ d ≤ Real.exp L ∧
      Real.exp (-2*L) ≤ ξ^2 ∧ Real.exp (-(4*U)) ≤ ξ^2 := by
  intro a b U L
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hlogη : Real.log η ≤ 0 := Real.log_nonpos hη.le hη1
  have hlogξ : Real.log ξ ≤ ξ-1 := Real.log_le_sub_one_of_pos hξ
  have hu : U = (Real.log d-Real.log δ)/2-Real.log ξ := by
    dsimp only [a,b,U]
    rw [Real.log_div hd0.ne' (pow_ne_zero 2 hξ.ne'),Real.log_pow]
    ring
  have hL : L = Real.log d-Real.log η-Real.log δ/2-Real.log ξ := by
    dsimp only [L]
    rw [Real.log_div hd0.ne' (by positivity : (0:ℝ) < η*Real.sqrt δ*ξ).ne',
      Real.log_mul (mul_ne_zero hη.ne' hsδ.ne') hξ.ne',
      Real.log_mul hη.ne' hsδ.ne', Real.log_sqrt hδ.le]
    ring
  have hξ2 : Real.exp (2*Real.log ξ) = ξ^2 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hξ] using Real.exp_nat_mul (Real.log ξ) 2
  have ht₁ : -2*L ≤ 2*Real.log ξ := by linarith only [hL,hlogd,hlogη,hlogδ]
  have ht₂ : -(4*U) ≤ 2*Real.log ξ := by linarith only [hu,hlogd,hlogδ,hlogξ,hξq]
  refine ⟨?_,?_,?_,?_,(Real.exp_le_exp.mpr ht₁).trans_eq hξ2,
    (Real.exp_le_exp.mpr ht₂).trans_eq hξ2⟩
  · linarith only [hu,hlogd,hlogδ,hlogξ,hξq]
  · dsimp only [U]; ring
  · linarith only [hu,hL,hlogd,hlogη]
  · rw [← Real.exp_log hd0]
    apply Real.exp_le_exp.mpr
    linarith only [hL,hlogη,hlogδ,hlogξ,hξq]

end SqrtDiffusion.NovemberGridPadding.SinglePath
