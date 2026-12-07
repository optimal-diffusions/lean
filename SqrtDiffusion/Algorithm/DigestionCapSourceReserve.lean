import SqrtDiffusion.Algorithm.DigestionPaidRows

/-! Long-window cap arithmetic in the normalization of the previous
`visit_cap_from_two_time` theorem. No statistical visit premise is assumed
as solved by this file. -/

noncomputable section

namespace SqrtDiffusion.Algorithm.Digestion

theorem long_visitCap_reserve {B CK CO T hc ell D σ ds : ℝ} {J N : ℕ}
    (hT : 1 ≤ T) (hds : 8*T^2 ≤ ds) (hhc : 0 < hc) (hcoarse : hc ≤ T)
    (hB : 0 ≤ B) (hCK : 2*B ≤ CK) (hσ : 0 < σ)
    (hterm : 0 ≤ 5*CO*ell*Real.sqrt D) :
    B*(1+T/hc+(J : ℝ))+(B/σ)*(5*CO*ell*Real.sqrt D) ≤
      (visitCap CK CO T hc ell D σ ds J N : ℝ) := by
  rw [visitCap_long CK CO T hc ell D σ ds J N hT hds]
  let S := T/hc+(J : ℝ)+5*CO*ell*Real.sqrt D/σ
  have hf : 1 ≤ T/hc := (le_div_iff₀ hhc).2 (by simpa using hcoarse)
  have hS : 1 ≤ S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α:=ℝ) J,div_nonneg hterm hσ.le]
  calc
    _ = B*(1+S) := by dsimp [S]; ring
    _ ≤ (2*B)*S := by
      have hm := mul_le_mul_of_nonneg_left (show 1+S ≤ 2*S by linarith) hB
      nlinarith only [hm]
    _ ≤ CK*S := mul_le_mul_of_nonneg_right hCK (zero_le_one.trans hS)
    _ ≤ _ := Nat.le_ceil _

theorem long_occupation_threshold_reserve {C CO T ell D ds : ℝ}
    (hT : 1 ≤ T) (hds : 8*T^2 ≤ ds) (hell : T ≤ ell) (hD : ds ≤ D)
    (hC : 0 ≤ C) (hCO : 2*C ≤ 5*CO) :
    C*T*(Real.sqrt ds+T) ≤ 5*CO*ell*Real.sqrt D := by
  have ht0 : 0 ≤ T := zero_le_one.trans hT
  have ht2 : T^2 ≤ ds := by nlinarith only [hds,sq_nonneg T]
  have ht : T ≤ Real.sqrt ds := by
    have hs := Real.sqrt_le_sqrt ht2
    simpa only [Real.sqrt_sq ht0] using hs
  have hroot : Real.sqrt ds ≤ Real.sqrt D := Real.sqrt_le_sqrt hD
  have hnon : 0 ≤ ell := ht0.trans hell
  have hm : Real.sqrt ds+T ≤ 2*Real.sqrt D := by linarith
  calc
    _ ≤ (C*T)*(2*Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hC ht0)
    _ ≤ (C*ell)*(2*Real.sqrt D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell hC) (by positivity)
    _ = (2*C)*(ell*Real.sqrt D) := by ring
    _ ≤ (5*CO)*(ell*Real.sqrt D) :=
      mul_le_mul_of_nonneg_right hCO (mul_nonneg hnon (Real.sqrt_nonneg _))
    _ = _ := by ring

end SqrtDiffusion.Algorithm.Digestion
