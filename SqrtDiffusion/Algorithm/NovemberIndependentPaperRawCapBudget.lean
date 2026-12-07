import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudget
import SqrtDiffusion.Algorithm.NovemberPaperVisitClockTail
import SqrtDiffusion.November.CapArithmetic

/-! A polynomial envelope for the uncropped physical cap itself. This pays
the exact `hNum` with m equal to the literal prescribedCap, even if larger
than N_grid. It does not appeal to a change of sampler, cap, or endpoint law. -/
noncomputable section
open SqrtDiffusion.November
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

def explicitOverflowGuard (C : ℝ) : ℕ := Nat.ceil (4000000*C)
def explicitOverflowCM (I C : ℝ) : ℝ :=
  194560000000000*(2*(explicitOverflowGuard C:ℝ)+3)*(I*C^3)

theorem explicitOverflowCM_bounds {I C ch : ℝ} (hI : 0 < I) (hC : 1 ≤ C)
    (hch : 0 < ch) (hInv : 1/ch ≤ I*C^3) :
    4000000*C ≤ (explicitOverflowGuard C:ℝ) ∧ 0 < explicitOverflowCM I C ∧
      194560000000000*(2*(explicitOverflowGuard C:ℝ)+3) ≤ explicitOverflowCM I C*ch ∧
      explicitOverflowCM I C ≤ (194560000000000*8000005*I)*C^4 := by
  have hC0 := zero_lt_one.trans_le hC
  have hStep := (div_le_iff₀ hch).mp hInv
  have hceil : (explicitOverflowGuard C:ℝ) ≤ 4000000*C+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4000000*C)).le
  refine ⟨Nat.le_ceil _,by dsimp [explicitOverflowCM]; positivity,?_,?_⟩
  · dsimp only [explicitOverflowCM]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hStep
  · have hb : 2*(explicitOverflowGuard C:ℝ)+3 ≤ 8000005*C := by linarith only [hceil,hC]
    dsimp only [explicitOverflowCM]
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 194560000000000*I*C^3 by positivity)]

private theorem polynomial_cap_bound {C L T D d η ch I B CM : ℝ}
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hT : 0 < T) (hTL : T ≤ L) (hd : 1 ≤ d) (hdE : d ≤ Real.exp L)
    (hDE : D = d+L) (hη : 0 < η) (hη1 : η ≤ 1) (hch : 0 < ch) (_hI : 0 ≤ I)
    (hinv : 1/ch ≤ I*C^3) (hM : 0 ≤ CM) (hB : 0 ≤ B) (hCM : CM ≤ B*C^4) :
    let x := C*L
    let σ := ch/(4*x)
    let _N := paperGridCount T D σ
    let J := paperGridDepth T D σ η
    let hc := paperCoarseStep T D σ η
    1 ≤ T*D/(4*σ) →
      (prescribedCap CM T hc J x d:ℝ) ≤ (B*(4+2*I+(2+1/Real.log 2))+1)*C^8*L^2*Real.exp L := by
  intro x σ N J hc hcount
  have hC0 := zero_lt_one.trans_le hC
  have hL0 := zero_lt_one.trans_le hL
  have hx : 0 < x := mul_pos hC0 hL0
  have hD : 1 ≤ D := by linarith only [hDE,hd,hL]
  have hD0 := zero_lt_one.trans_le hD
  have hσ : 0 < σ := div_pos hch (by positivity)
  have hDexp : D ≤ 2*Real.exp L := by linarith only [hDE,hdE,Real.add_one_le_exp L]
  have hE : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL0.le
  have hΦ : 4*σ = ch/x := by dsimp only [σ]; field_simp
  obtain ⟨hfpos,_,_,hN⟩ := fine_step_rounding hT hD0 hσ hcount
  obtain ⟨hhf,_,_,hpow⟩ := coarse_step_rounding hT hD hσ hη hη1 hcount
  have hhc : 0 < hc := hfpos.trans_le hhf
  have hNR : 0 < (N:ℝ) := zero_lt_one.trans_le (hcount.trans (Nat.le_ceil _))
  have hgrid : T/hc ≤ (N:ℝ) := by
    apply (div_le_iff₀ hhc).mpr
    calc
      _ = (N:ℝ)*paperFineStep T D σ := by change T=(N:ℝ)*(T/(N:ℝ)); field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hhf hNR.le
  let Y := C^4*L^2*Real.exp L
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hL)) hE
  have hLY : L ≤ Y := by
    have hl2 : L ≤ L^2 := by nlinarith only [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    have hm := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC (n := 4)) hE) (sq_nonneg L)
    dsimp only [Y]
    nlinarith only [hl2,hm]
  have hNup : (N:ℝ) ≤ 1+2*I*Y := by
    rw [hΦ,div_div_eq_mul_div] at hN
    have hu : T*D*x ≤ L*(2*Real.exp L)*x :=
      mul_le_mul_of_nonneg_right (mul_le_mul hTL hDexp hD0.le hL0.le) hx.le
    have hb := mul_le_mul hu hinv (one_div_pos.mpr hch).le (by positivity : 0 ≤ L*(2*Real.exp L)*x)
    rw [div_eq_mul_one_div] at hN
    dsimp only [Y,x] at *
    nlinarith only [hN,hb]
  let G := 2+1/Real.log 2
  have hG : 0 ≤ G := by dsimp only [G]; have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hJPow : (2:ℝ)^J ≤ 2*Real.sqrt (d+L) := by
    rw [← hDE]
    exact hpow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hJ : (J:ℝ) ≤ G*Y := (paper_grid_depth_le (zero_le_one.trans hd) hL hdE hJPow).trans (mul_le_mul_of_nonneg_left hLY hG)
  have hSQ : Real.sqrt d ≤ Real.exp L := (Real.sqrt_le_self_iff.mpr (Or.inr hd)).trans hdE
  have hTE : T ≤ Real.exp L := by linarith only [hTL,Real.add_one_le_exp L]
  have hO : x*T*(Real.sqrt d+T) ≤ 2*Y := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hTL hx.le)
      (add_le_add hSQ hTE) (add_nonneg (Real.sqrt_nonneg _) hT.le) (mul_nonneg hx.le hL0.le)
    have h14 : C ≤ C^4 := (pow_one C).symm.le.trans (pow_le_pow_right₀ hC (by decide : 1 ≤ (4:ℕ)))
    have h2 := mul_le_mul_of_nonneg_right h14 (show 0 ≤ 2*L^2*Real.exp L by positivity)
    dsimp only [x,Y] at *
    nlinarith only [h1,h2]
  have hshort : 1+T/hc+(J:ℝ)+x*T*(Real.sqrt d+T) ≤ (4+2*I+G)*Y := by
    nlinarith only [hgrid,hNup,hJ,hY,hO]
  have hneg : 0 ≤ 1+T/hc+(J:ℝ)+x*T*(Real.sqrt d+T) := by positivity
  have hb := mul_le_mul hCM hshort hneg (mul_nonneg hB (pow_nonneg hC0.le _))
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hM hneg)).le
  have hWide : 1 ≤ C^4*Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hY
  unfold prescribedCap
  dsimp only [G,Y] at *
  nlinarith only [hb,hceil,hWide]

/-- Direct `hNum` for the genuine raw paper cap: no input bound on this
cap, no replacement by min(M,N), and no assertion that the two capped
samplers are interchangeable. The same confidence may be increased for
other margins. The chosen coefficient simultaneously supplies the original
physical cap's lower reserve. -/
theorem paper_corrector_budget_at_uncropped_prescribedCap {I : ℝ} (hI : 0 < I) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C d ds η δ ξ ch : ℝ},
      Cstar ≤ C → 2 ≤ d → 1 ≤ ds → ds ≤ d →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 → 0 < ch → ch ≤ 1 → 1/ch ≤ I*C^3 →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := ds+L
      let x := C*L
      let σ := ch/(4*x)
      let J := paperGridDepth T D σ η
      let hcoarse := paperCoarseStep T D σ η
      let CM := explicitOverflowCM I C
      let m := prescribedCap CM T hcoarse J x ds
      4000000*C ≤ (explicitOverflowGuard C:ℝ) ∧ 0 < CM ∧
        194560000000000*(2*(explicitOverflowGuard C:ℝ)+3) ≤ CM*ch ∧
        (m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-(2+x))+4*Real.exp (-x)) ≤ ξ^2 := by
  let B := 194560000000000*8000005*I
  let G := 2+1/Real.log 2
  let A := (B*(4+2*I+G)+1)*(180*Real.exp 1+4)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  obtain ⟨Cs,hCs,H⟩ := paper_confidence_absorbs_polynomial (a := 1) (B := 1) (A := A) (by norm_num)
    (by dsimp only [A]; positivity) 2 8
  refine ⟨Cs,hCs,?_⟩
  intro C d ds η δ ξ ch hCsC hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 hch hch1 hInv L T D x σ J hcoarse CM m
  have hC := hCs.trans hCsC
  have hGeom := paper_log_scales hd hds hdsd hη hη1 hδ hδ1 hξ hξ4.le hC hch hch1
  have hTdef : (1/2)*Real.log (d/(δ*ξ^2)) = T := by dsimp only [T,paperQueryHorizon]; ring
  rw [hTdef] at hGeom
  obtain ⟨hL2,hT1,hTL,_,hLx,_,_,hCount⟩ := hGeom
  have hL : 1 ≤ L := by change 2 < L at hL2; linarith only [hL2]
  have hd1 : 1 ≤ d := by linarith only [hd]
  have hTime := paper_visit_clock_tail_from_inputs hd1 hδ hδ1 hη hη1 hξ hξ4
  have hExp : d ≤ Real.exp L := hTime.2.2.2.1
  have hξlog : -Real.log ξ ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos _) hTime.2.2.2.2.1
    change Real.log (Real.exp (-2*L)) ≤ Real.log (ξ^2) at hh
    rw [Real.log_exp,Real.log_pow] at hh
    norm_num at hh
    linarith only [hh]
  obtain ⟨hguard,hpos,hreserve,hPoly⟩ := explicitOverflowCM_bounds hI hC hch hInv
  refine ⟨hguard,hpos,hreserve,?_⟩
  have hp : (m:ℝ) ≤ (B*(4+2*I+G)+1)*C^8*L^2*Real.exp L := polynomial_cap_bound
    hC hL (zero_lt_one.trans hT1) hTL hds (hdsd.trans hExp) (D := D) rfl hη hη1 hch hI.le hInv
    hpos.le hB hPoly hCount
  have hx0 : 0 ≤ x := zero_le_one.trans hLx
  have h16 : 1 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (by linarith only [Real.exp_one_lt_three])
  have hdec : (16:ℝ)^(-(2+x)) ≤ Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<16)]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right h16 (show 0 ≤ 2+x by positivity)]
  have he : Real.exp L*Real.exp (-x) = Real.exp ((1-1*C)*L) := by
    rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
  calc
    _ ≤ ((B*(4+2*I+G)+1)*C^8*L^2*Real.exp L)*((180*Real.exp 1+4)*Real.exp (-x)) :=
      mul_le_mul hp (by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hdec (by positivity)) le_rfl)
        (by positivity) (by positivity)
    _ = A*L^2*C^8*Real.exp ((1-1*C)*L) := by rw [← he]; dsimp only [A]; ring
    _ ≤ _ := H hCsC hL hξ hξlog

end SqrtDiffusion.NovemberGridPadding.SinglePath
