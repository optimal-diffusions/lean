import SqrtDiffusion.Algorithm.DigestionGridMargins
import SqrtDiffusion.November.PersistenceRoundedWork
import SqrtDiffusion.Algorithm.NovemberCappedQuerySchedule

/-! Deterministic raw work on the new two-regime ceiling, not the old
always-occupation cap. The long branch consumes reciprocal coarse length;
the short branch consumes the literal finest-grid ceiling. -/
noncomputable section
open Real
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November
namespace SqrtDiffusion.Algorithm.Digestion

theorem visitCap_work
    {T hc ds ell eta cSigma CK CO : ℝ} {J N : ℕ}
    (hT : 0 ≤ T) (hTell : T ≤ ell) (hel : 1 ≤ ell) (hds : 1 ≤ ds) (hη : 0 ≤ eta)
    (hσ : 0 < cSigma) (hhc : 0 < hc) (hCK : 0 ≤ CK) (hCO : 0 ≤ CO)
    (hInv : hc⁻¹ ≤ (2/cSigma)*ell*max (sqrt (ds+ell)) (eta*(ds+ell)))
    (hJ : (J:ℝ) ≤ 2*ell)
    (hShort : ¬(1 ≤ T ∧ 8*T^2 ≤ ds) → ds ≤ 8*ell^2)
    (hN : N = ⌈T*(ds+ell)/(cSigma/ell)⌉₊) :
    let C := max (1+4/cSigma) (1+CK*(4/cSigma+2+10*CO/cSigma))
    (visitCap CK CO T hc ell (ds+ell) (cSigma/ell) ds J N:ℝ) ≤
      C*ell^3*(sqrt ds+eta*ds) := by
  intro C
  let S := sqrt ds+eta*ds
  have hd0 : 0 ≤ ds := zero_le_one.trans hds
  have el0 : 0 ≤ ell := zero_le_one.trans hel
  have elp : 0 < ell := zero_lt_one.trans_le hel
  have hS : 1 ≤ S := (one_le_sqrt.mpr hds).trans (le_add_of_nonneg_right (mul_nonneg hη hd0))
  have hD : ds+ell ≤ 2*ell*ds := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hel) hd0,
      mul_nonneg (sub_nonneg.mpr hds) el0]
  have hsqrt : sqrt (ds+ell) ≤ 2*ell*sqrt ds := by
    apply sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt hd0]
    calc
      ds+ell ≤ 2*ell*ds := hD
      _ ≤ 2*(ell^2)*ds := by gcongr; nlinarith only [mul_nonneg (sub_nonneg.mpr hel) el0]
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ell) hd0]
  have hν : max (sqrt (ds+ell)) (eta*(ds+ell)) ≤ 2*ell*S := by
    apply max_le
    · exact hsqrt.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hη hd0)) (by positivity))
    · refine (mul_le_mul_of_nonneg_left hD hη).trans ?_
      calc
        _ = (2*ell)*(eta*ds) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (sqrt_nonneg ds)) (by positivity)
  have hE : 1 ≤ ell^3*S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hel) hS
  have hE1 : ell ≤ ell^3*S := by
    have h2 : ell ≤ ell^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hel) el0,
        mul_nonneg (sub_nonneg.mpr hel) (sq_nonneg ell)]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hS)
  by_cases hL : 1 ≤ T ∧ 8*T^2 ≤ ds
  · rw [visitCap_long _ _ _ _ _ _ _ _ _ _ hL.1 hL.2]
    have hcoarse : T/hc ≤ (4/cSigma)*(ell^3*S) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ T*((2/cSigma)*ell*max (sqrt (ds+ell)) (eta*(ds+ell))) :=
          mul_le_mul_of_nonneg_left hInv hT
        _ ≤ ell*((2/cSigma)*ell*(2*ell*S)) := by gcongr
        _ = _ := by ring
    have hJ' : (J:ℝ) ≤ 2*(ell^3*S) := hJ.trans (mul_le_mul_of_nonneg_left hE1 (by norm_num))
    have hOcc : 5*CO*ell*sqrt (ds+ell)/(cSigma/ell) ≤ (10*CO/cSigma)*(ell^3*S) := by
      have h := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 5*CO*ell by positivity)
      apply (div_le_iff₀ (div_pos hσ elp)).2
      calc
        _ ≤ 5*CO*ell*(2*ell*sqrt ds) := h
        _ ≤ 5*CO*ell*(2*ell*S) := by gcongr; exact le_add_of_nonneg_right (mul_nonneg hη hd0)
        _ = _ := by field_simp; ring
    have hArg : 0 ≤ CK*(T/hc+(J:ℝ)+5*CO*ell*sqrt (ds+ell)/(cSigma/ell)) := by positivity
    have hcCount := (Nat.ceil_lt_add_one hArg).le
    calc
      _ ≤ CK*(T/hc+(J:ℝ)+5*CO*ell*sqrt (ds+ell)/(cSigma/ell))+1 := hcCount
      _ ≤ CK*((4/cSigma)*(ell^3*S)+2*(ell^3*S)+(10*CO/cSigma)*(ell^3*S))+
          ell^3*S := add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hcoarse hJ') hOcc) hCK) hE
      _ = (1+CK*(4/cSigma+2+10*CO/cSigma))*(ell^3*S) := by ring
      _ ≤ C*(ell^3*S) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · rw [visitCap_fine _ _ _ _ _ _ _ _ _ _ hL,hN]
    have hds' : sqrt ds ≤ 3*ell :=
      sqrt_le_iff.2 ⟨by positivity, (hShort hL).trans (by nlinarith only [sq_nonneg ell])⟩
    have hdS : ds ≤ 3*ell*sqrt ds := by
      have h := mul_le_mul_of_nonneg_right hds' (sqrt_nonneg ds)
      rwa [← pow_two,sq_sqrt hd0] at h
    have hDS : ds+ell ≤ 4*ell*S := by
      have hE' := mul_le_mul_of_nonneg_left hS el0
      have hS' := mul_le_mul_of_nonneg_left (show sqrt ds ≤ S from
        le_add_of_nonneg_right (mul_nonneg hη hd0)) (show 0 ≤ 3*ell by positivity)
      nlinarith only [hdS,hE',hS']
    have hg : T*(ds+ell)/(cSigma/ell) ≤ (4/cSigma)*(ell^3*S) := by
      apply (div_le_iff₀ (div_pos hσ elp)).2
      calc
        _ ≤ ell*(4*ell*S) := by gcongr
        _ = _ := by field_simp
    calc
      _ ≤ T*(ds+ell)/(cSigma/ell)+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (4/cSigma)*(ell^3*S)+ell^3*S := add_le_add hg hE
      _ = (1+4/cSigma)*(ell^3*S) := by ring
      _ ≤ C*(ell^3*S) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

end SqrtDiffusion.Algorithm.Digestion
