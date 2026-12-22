import SqrtDiffusion.CurrentUpper.SourceSiteBudgetScalar
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Absorb the source predictor's cubic confidence factor while retaining
one factor for the number of permitted lengths. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem source_cubic_exponential {ell : ℝ} (hell : 0≤ell) :
    ell^3*Real.exp (-ell/8)≤(48:ℝ)^3*Real.exp (-ell/1024) := by
  have h:= (Real.mul_exp_neg_le_exp_neg_one (ell/48)).trans
    (Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ)≤0))
  have hm : ell*Real.exp (-ell/48)≤48:=by
    rw [show -(ell/48)= -ell/48 by ring] at h
    nlinarith only [h]
  have hp:=pow_le_pow_left₀ (mul_nonneg hell (Real.exp_pos _).le) hm 3
  have heq : ell^3*Real.exp (-ell/16)=(ell*Real.exp (-ell/48))^3:=by
    rw [mul_pow,←Real.exp_nat_mul]
    congr 1
    congr 1
    ring
  have hb : ell^3*Real.exp (-ell/16)≤(48:ℝ)^3:=heq.trans_le hp
  calc
    _=(ell^3*Real.exp (-ell/16))*Real.exp (-ell/16):=by
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring
    _≤(48:ℝ)^3*Real.exp (-ell/16):=mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _≤(48:ℝ)^3*Real.exp (-ell/1024):=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hell])) (by norm_num)

end SqrtDiffusion.CurrentUpper
