import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingPointwise
import DiffusionLower.CurrentManuscript.Classes

/-! All-positive promises survive literal zero padding with an ambient moment allowance. -/

noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1600000

theorem originalPadUnitInput_allTimePointwise {m p : ℕ} {esc : ℝ} (hm : 0<m)
    (I : OriginalPaddableUnitInput m (m+p) esc)
    (hPoint : ∀t,0<t → ∀x,sqrt t*‖I.field t x-exactScore I.prior t x‖≤esc) :
    AllTimePointwiseScore (originalPadUnitInput hm I) := by
  intro t ht x
  let h := originalPadDim m p
  change sqrt t*‖Dense.embeddedField h 1 I.field t x-exactScore (Dense.embeddedPrior h 1 I.prior) t x‖≤esc
  have hScore : exactScore (Dense.embeddedPrior h 1 I.prior) t x=
      Dense.embeddedField h 1 (exactScore I.prior) t x := by
    rw [Dense.exactScore_embeddedPrior h zero_lt_one ht I.prior I.memLp]
    simp only [Dense.embeddedField,ite_eq_left ht]
  rw [hScore]
  have heq : Dense.embeddedField h 1 I.field t x-Dense.embeddedField h 1 (exactScore I.prior) t x=
      Dense.padding h (I.field t (Dense.projection h x)-exactScore I.prior t (Dense.projection h x)) := by
    simp only [Dense.embeddedField,ite_eq_left ht,Dense.localVariance,Dense.localPoint,
      one_pow,div_one,inv_one,one_smul,map_sub]
    abel
  rw [heq,Dense.norm_padding]
  exact hPoint t ht _

theorem embeddedField_spatial_sharp {m d : ℕ} (hmd : m≤d) (f : Field m) {K : ℝ} (hK : 0≤K)
    (hf : ∀t,0<t → ∀x y,‖f t x-f t y‖≤(t⁻¹+K/t^2)*‖x-y‖) :
    ∀t,0<t → ∀x y,‖Dense.embeddedField hmd 1 f t x-Dense.embeddedField hmd 1 f t y‖≤
      (t⁻¹+K/t^2)*‖x-y‖ := by
  intro t ht x y
  have hb : t⁻¹≤t⁻¹+K/t^2 := le_add_of_nonneg_right (div_nonneg hK (sq_nonneg t))
  have hLocal : SpatialLipschitzOn t (t⁻¹+K/t^2) f := by
    intro s hs x y
    have hs0 : 0<s := ht.trans_le hs
    apply (hf s hs0 x y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hInv : s⁻¹≤t⁻¹ := (inv_le_inv₀ hs0 ht).mpr hs
    have hSq : t^2≤s^2 := (sq_le_sq₀ ht.le hs0.le).mpr hs
    exact add_le_add hInv (div_le_div_of_nonneg_left hK (sq_pos_of_pos ht) hSq)
  exact RevisedPadding.spatial_pad hmd ht hb f hLocal t le_rfl x y

theorem originalPadUnitInput_allTimeBoth {m p : ℕ} {esc K : ℝ} (hm : 0<m)
    (I : OriginalPaddableUnitInput m (m+p) esc) (he : 0≤esc) (hK : 0≤K)
    (hPoint : ∀t,0<t → ∀x,sqrt t*‖I.field t x-exactScore I.prior t x‖≤esc)
    (hLip : ∀t,0<t → ∀x y,
      ‖exactScore I.prior t x-exactScore I.prior t y‖≤(t⁻¹+K*((m+p:ℕ):ℝ)/t^2)*‖x-y‖ ∧
      ‖I.field t x-I.field t y‖≤(t⁻¹+K*((m+p:ℕ):ℝ)/t^2)*‖x-y‖) :
    originalPadUnitInput hm I∈allTimePointwiseBothScoresClass (m+p) ((m+p:ℕ):ℝ) 1 esc (1+K) := by
  have hPoint' := originalPadUnitInput_allTimePointwise hm I hPoint
  refine ⟨hPoint',allTimePointwise_implies_scoreError _ he hPoint',?_⟩
  intro t ht x y
  let h := originalPadDim m p
  have hK' : 0≤K*((m+p:ℕ):ℝ) := mul_nonneg hK (Nat.cast_nonneg _)
  have hTrue := embeddedField_spatial_sharp h (exactScore I.prior) hK' (fun s hs a b => (hLip s hs a b).1) t ht x y
  have hApprox := embeddedField_spatial_sharp h I.field hK' (fun s hs a b => (hLip s hs a b).2) t ht x y
  have hEq (z : Euc (m+p)) : exactScore (originalPadUnitInput hm I).prior t z=
      Dense.embeddedField h 1 (exactScore I.prior) t z := by
    change exactScore (Dense.embeddedPrior h 1 I.prior) t z=_
    rw [Dense.exactScore_embeddedPrior h zero_lt_one ht I.prior I.memLp]
    simp only [Dense.embeddedField,ite_eq_left ht]
  have hdR : (1:ℝ)≤((m+p:ℕ):ℝ) := by exact_mod_cast (show 1≤m+p by omega)
  have hCoeff : t⁻¹+K*((m+p:ℕ):ℝ)/t^2≤(1+K)*(((m+p:ℕ):ℝ)/t+((m+p:ℕ):ℝ)*1/t^2) := by
    have hh := div_le_div_of_nonneg_right hdR ht.le
    have hKnon : 0≤K*(((m+p:ℕ):ℝ)/t) := by positivity
    rw [inv_eq_one_div]
    have hEq : (1+K)*(((m+p:ℕ):ℝ)/t+((m+p:ℕ):ℝ)*1/t^2)=
        ((m+p:ℕ):ℝ)/t+K*((m+p:ℕ):ℝ)/t^2+(K*(((m+p:ℕ):ℝ)/t)+((m+p:ℕ):ℝ)/t^2) := by ring
    rw [hEq]
    have hMain : 1/t+K*((m+p:ℕ):ℝ)/t^2≤((m+p:ℕ):ℝ)/t+K*((m+p:ℕ):ℝ)/t^2 := add_le_add hh le_rfl
    have hRest : 0≤K*(((m+p:ℕ):ℝ)/t)+((m+p:ℕ):ℝ)/t^2 := add_nonneg hKnon (by positivity)
    have hEnd : ((m+p:ℕ):ℝ)/t+K*((m+p:ℕ):ℝ)/t^2≤
        ((m+p:ℕ):ℝ)/t+K*((m+p:ℕ):ℝ)/t^2+(K*(((m+p:ℕ):ℝ)/t)+((m+p:ℕ):ℝ)/t^2) :=
      le_add_of_nonneg_right hRest
    exact hMain.trans hEnd
  rw [hEq x,hEq y]
  exact ⟨hTrue.trans (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)),
    hApprox.trans (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _))⟩

end DiffusionLower.CurrentManuscript
