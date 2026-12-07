import SqrtDiffusion.Algorithm.DigestionUniformSourceLedger
import SqrtDiffusion.Algorithm.NovemberPaperExceptionCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical terms of the revised fixed-selector / Picard / predictor
ledger. The selector confidence is ell, while the predictor confidence
is ell/Csp; neither is silently identified with the other. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

def nativeSourceNum (N J K q np : ℕ) (D' ell Csp : ℝ) : ℝ :=
  (N:ℝ)*(6+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*D'+2*np))*
    Real.exp (-(ell/(512*Csp)))

theorem native_source_numerical_profile (N J K q np : ℕ) {D' ell Csp c : ℝ}
    (hD : 0 ≤ D') (hE : 0 ≤ ell) (hCsp : 1 ≤ Csp) (hc : 0 < c) (hq : ell ≤ (q:ℝ)) :
    let L₁ := ell/Csp
    let S := ENNReal.ofReal (Real.exp (-ell))+actualSelectorNum q ell c
    let R := ((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D'*ENNReal.ofReal (Real.exp (-ell/2))
    let P := (np:ℝ≥0∞)*(ENNReal.ofReal 2 ^ (-L₁)+ENNReal.ofReal (Real.exp (-L₁/2)))
    (N:ℝ≥0∞)*(S+((J+1:ℕ):ℝ≥0∞)*(R+P)) ≤ ENNReal.ofReal (nativeSourceNum N J K q np D' ell Csp) := by
  intro L₁ S R P
  let α : ℝ := 1/512
  let A : ℝ := (N:ℝ)*(5+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*D'+2*np))
  have hCpos : 0 < Csp := zero_lt_one.trans_le hCsp
  have hL₁ : 0 ≤ L₁ := div_nonneg hE hCpos.le
  have hL₁E : L₁ ≤ ell := div_le_self hE hCsp
  have hAL₁ : α*L₁ ≤ ell := by dsimp only [α]; linarith only [hL₁,hL₁E]
  have hq256 : α*L₁ ≤ (q:ℝ)/256 := by dsimp only [α]; linarith only [hL₁,hL₁E,hq]
  have hαlog : α ≤ Real.log 2 := by dsimp only [α]; linarith only [Real.log_two_gt_d9]
  have hqL₁ : α*L₁ ≤ (q:ℝ) := hAL₁.trans hq
  have hK : Csp*L₁ = ell := by unfold L₁; field_simp
  have hExpRatio : (2*c*ell)/(2*c) = ell := mul_div_cancel_left₀ _ (by positivity)
  have hBound := paper_exception_count_le_exponential_ennreal
    (ell:=L₁) (tail:=ell) (k:=ell) (L:=2*c*ell) (c:=c) (Csp:=Csp) (α:=α) (D:=D')
    hL₁ hD (n:=N) (j:=J) (p:=np) (K:=K) (q:=q)
    hAL₁ hq256 (by
      have h₁ := mul_le_mul_of_nonneg_left hL₁E (show 0 ≤ α by unfold α; norm_num)
      exact h₁.trans (mul_le_mul_of_nonneg_right hαlog hE))
    hqL₁ (hExpRatio.symm ▸ hAL₁) hαlog (by unfold α; norm_num)
    (by unfold α; linarith only [hCsp])
  have hBase : (N:ℝ≥0∞)*(actualSelectorNum q ell c+((J+1:ℕ):ℝ≥0∞)*(R+P)) ≤
      ENNReal.ofReal (A*Real.exp (-(α*L₁))) := by
    simpa only [A,R,P,actualSelectorNum,hK] using hBound
  have hPlus : (N:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-ell)) ≤
      ENNReal.ofReal ((N:ℝ)*Real.exp (-(α*L₁))) := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hAL₁])) (Nat.cast_nonneg _)
  calc
    _ = (N:ℝ≥0∞)*(actualSelectorNum q ell c+((J+1:ℕ):ℝ≥0∞)*(R+P))+
        (N:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-ell)) := by unfold S; ring
    _ ≤ ENNReal.ofReal (A*Real.exp (-(α*L₁)))+
      ENNReal.ofReal ((N:ℝ)*Real.exp (-(α*L₁))) := add_le_add hBase hPlus
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold A nativeSourceNum α L₁
      have hh : -((1 / 512:ℝ) * (ell / Csp)) = -(ell/(512*Csp)) := by ring
      rw [hh]
      ring

/-- The exact numerical profile has a dimension-quadratic polynomial
prefactor. This part does not take a square root of, or add factors to, the
learned score term. -/
theorem native_source_numerical_polynomial {N J K q np : ℕ} {D ell Csp F Q P U : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ ell)
    (hF : 0 ≤ F) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hN : (N:ℝ) ≤ F*D*ell^2) (hJ : (J:ℝ)+1 ≤ 3*ell)
    (hq : (q:ℝ) ≤ Q*ell) (hnp : (np:ℝ) ≤ P*ell^3) (hK : (K:ℝ)+1 ≤ U*ell) :
    nativeSourceNum N J K q np (4*D) ell Csp ≤
      F*(6+2*Q+3*(4*U+2*P))*D^2*ell^6*Real.exp (-(ell/(512*Csp))) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hE0 : 0 ≤ ell := zero_le_one.trans hE
  have hp := le_mul_of_one_le_right hE0 (one_le_pow₀ (n:=2) hE)
  have hE3 : ell ≤ ell^3 := hp.trans_eq (by ring)
  have hE4 : ell ≤ ell^4 := (le_mul_of_one_le_right hE0 (one_le_pow₀ (n:=3) hE)).trans_eq (by ring)
  have hA : ((K:ℝ)+1)*(4*D)+2*np ≤ (4*U+2*P)*D*ell^3 := by
    have hs := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 4*D)
    have hS := mul_le_mul_of_nonneg_left hE3 (by positivity : 0 ≤ U*(4*D))
    have hP' := mul_le_mul_of_nonneg_left hnp (show (0:ℝ) ≤ 2 by norm_num)
    have hP'' := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*P*ell^3)
    nlinarith only [hs,hS,hP',hP'']
  have hS : (6+2*q:ℝ) ≤ (6+2*Q)*D*ell^4 := by
    have hq' := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 2 by norm_num)
    have h := mul_le_mul_of_nonneg_left hE4 (by positivity : 0 ≤ 6+2*Q)
    have hD' := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (6+2*Q)*ell^4)
    linarith only [hq',h,hD',hE]
  have hJ' := mul_le_mul hJ hA (by positivity : 0 ≤ ((K:ℝ)+1)*(4*D)+2*np)
    (by positivity : 0 ≤ 3*ell)
  have hSum : (6+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*(4*D)+2*np)) ≤
      ((6+2*Q+3*(4*U+2*P))*D*ell^4) := by nlinarith only [hS,hJ']
  have hAll := mul_le_mul hN hSum (by positivity : 0 ≤ (6+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*(4*D)+2*np)))
    (by positivity : 0 ≤ F*D*ell^2)
  unfold nativeSourceNum
  refine (mul_le_mul_of_nonneg_right hAll (Real.exp_nonneg _)).trans_eq ?_
  ring

end SqrtDiffusion.Algorithm.Digestion
