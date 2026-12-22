import DiffusionLower.CurrentManuscript.WrappedDyadicCalibration
import DiffusionLower.CurrentManuscript.WrappedInformationRange

/-! The actual compact-variance wrapped probability sum has the current logarithm. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 1800000

theorem wrapped_compact_probability_sum {ell : ℝ} (hL : 0<ell)
    {lo hi : ℝ≥0} (hlo : 0<lo) {ζ : ℝ} (hζ : 0<ζ) (hζ1 : ζ≤1) :
    ∃ Cwin Csum : ℝ, 0<Cwin ∧ 0<Csum ∧ ∀ {m N : ℕ}, 1≤m →
      ∀ s∈Icc lo hi, ∀ (p : Euc m) {esc : ℝ}, 0<esc → esc≤1 → currentScoreLog esc≤m →
      ∀ (indices : Finset ℕ), indices⊆Finset.range N →
      let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
      let W := wrappedWordReal ell s p
      let g := wrappedLogGradient ell s p
      (∑j∈indices,(iidLaw μ (2^j)).real
        {X | 2<likelihoodAverage W (2^j) X ∨ ζ*esc<‖weightedAverage W g (2^j) X‖})≤
        Csum*sqrt ((m:ℝ)*currentScoreLog esc) := by
  obtain ⟨A,Q,hA,hQ,hComp⟩ := wrapped_compact_information_constants hL (hi:=hi) hlo
  let Cwin := 8*(1+A)
  let K := 12*(3+4*Q^2)/ζ
  let Csum := 1+4*Cwin/log 2+K
  have hWin : 0<Cwin := by dsimp [Cwin]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hSum : 0<Csum := by dsimp [Csum]; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  refine ⟨Cwin,Csum,hWin,hSum,?_⟩
  intro m N hm s hs p esc he he1 hLm indices hindices μ W g
  have hs0 : 0<s := hlo.trans_le hs.1
  obtain ⟨hRange,hGradient⟩ := hComp s hs
  have hC0 := wrappedLogGradientUpper_nonneg (m:=m) hL hs0
  have hCQ : wrappedLogGradientUpper m ell s≤Q*sqrt (m:ℝ) := by
    dsimp [wrappedLogGradientUpper]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hGradient (sqrt_nonneg (m:ℝ))
  have hRange0 := (wrapped_information_range_pos hL hs0).le
  have haA : (((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0):ℝ)≤(1+A)^2 := by
    simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hRange0]
    nlinarith
  have hRem := wrapped_dyadic_remainder_calibration hm he he1 hζ hζ1 hA hQ hC0 hCQ
    (wrapped_information_variance_pos hL hs0) haA hLm
  let L := currentScoreLog esc
  let w := Cwin*sqrt ((m:ℝ)*L)
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hL1 : 1≤L := by dsimp [L,currentScoreLog]; linarith [log_nonpos he.le he1]
  have hD : 0<sqrt (m:ℝ) := sqrt_pos.mpr (by linarith)
  have hTotal := wrapped_gradient_dyadic_sum hL hs0 p hD (mul_pos hζ he)
    (show 0≤w by dsimp [w]; positivity) indices hindices
  have hOne : 1≤sqrt ((m:ℝ)*L) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (show (1:ℝ)≤(m:ℝ)*L by nlinarith)
  have hRoot : sqrt (m:ℝ)≤sqrt ((m:ℝ)*L) := sqrt_le_sqrt (by nlinarith)
  have hRem' : _≤K*sqrt (m:ℝ) := hRem
  apply hTotal.trans
  apply (show 1+4*w/log 2+_≤1+4*w/log 2+K*sqrt (m:ℝ) from add_le_add le_rfl hRem').trans
  have hRK := mul_le_mul_of_nonneg_left hRoot hK.le
  change 1+4*(Cwin*sqrt ((m:ℝ)*L))/log 2+K*sqrt (m:ℝ)≤(1+4*Cwin/log 2+K)*sqrt ((m:ℝ)*L)
  calc
    _ ≤ sqrt ((m:ℝ)*L)+4*(Cwin*sqrt ((m:ℝ)*L))/log 2+K*sqrt ((m:ℝ)*L) := by linarith
    _ = _ := by ring

end DiffusionLower.CurrentManuscript
