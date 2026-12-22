import DiffusionLower.CurrentManuscript.Classes
import DiffusionLower.Revision20261203.PreprocessingUnitDilationInput

/-! Scaling the literal all-positive-time promises. This reuses the actual
unitDilationInput and its exact score/oracle coordinates, and verifies the
additional all-time conditions independently of its inherited t≥δ promise.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem unitDilationInput_allTimeScore {d : ℕ} (hd : 1 ≤ d) {δ esc : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (I : Input d d 1 esc) (hI : AllTimeScoreError I) :
    AllTimeScoreError (unitDilationInput hd hδ hδ1 I) := by
  intro t ht
  change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
    (‖Cloud.dilateField (Real.sqrt δ) I.field t x -
      exactScore (Cloud.dilate (Real.sqrt δ) I.prior) t x‖ ^ 2)
      ∂smoothed (Cloud.dilate (Real.sqrt δ) I.prior) t) ≤ _
  rw [Cloud.scoreError_dilate (Real.sqrt_pos.mpr hδ) ht, Real.sq_sqrt hδ.le,
    ← mul_assoc, ← ENNReal.ofReal_mul ht.le]
  simpa only [div_eq_mul_inv] using hI (t / δ) (div_pos ht hδ)

theorem unitDilationInput_allTimePointwise {d : ℕ} (hd : 1 ≤ d) {δ esc : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (I : Input d d 1 esc) (hI : AllTimePointwiseScore I) :
    AllTimePointwiseScore (unitDilationInput hd hδ hδ1 I) := by
  intro t ht x
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.mpr hδ
  have hraw := hI (t / l ^ 2) (div_pos ht (sq_pos_of_pos hl)) (l⁻¹ • x)
  rw [Real.sqrt_div ht.le, Real.sqrt_sq hl.le] at hraw
  change Real.sqrt t * ‖Cloud.dilateField l I.field t x -
    exactScore (Cloud.dilate l I.prior) t x‖ ≤ esc
  rw [Cloud.dilateField, Cloud.exactScore_dilate hl ht, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), ← mul_assoc]
  simpa only [div_eq_mul_inv] using hraw

theorem variance_modulus_dilate {d : ℕ} {δ C : ℝ} (hδ : 0 < δ) (s : Field d)
    (h : ∀ u, 0 < u → ∀ x y : Euc d,
      ‖s u x - s u y‖ ≤ C * ((d : ℝ) / u + (d : ℝ) / u ^ 2) * ‖x - y‖)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖Cloud.dilateField (Real.sqrt δ) s t x - Cloud.dilateField (Real.sqrt δ) s t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * δ / t ^ 2) * ‖x - y‖ := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.mpr hδ
  have hls : l ^ 2 = δ := Real.sq_sqrt hδ.le
  have hs := h (t / l ^ 2) (div_pos ht (sq_pos_of_pos hl)) (l⁻¹ • x) (l⁻¹ • y)
  change ‖Cloud.dilateField l s t x - Cloud.dilateField l s t y‖ ≤ _
  simp only [Cloud.dilateField, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl)] at hs ⊢
  calc
    _ ≤ l⁻¹ * (C * ((d : ℝ) / (t / l ^ 2) + (d : ℝ) / (t / l ^ 2) ^ 2) *
        (l⁻¹ * ‖x - y‖)) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hl.le)
    _ = _ := by rw [← hls]; field_simp [hl.ne', ht.ne']

theorem unitDilationInput_allTimeBoth {d : ℕ} (hd : 1 ≤ d) {δ esc C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (I : Input d d 1 esc)
    (hI : I ∈ allTimeBothScoresClass d d 1 esc C) :
    unitDilationInput hd hδ hδ1 I ∈ allTimeBothScoresClass d d δ esc C := by
  refine ⟨unitDilationInput_allTimeScore hd hδ hδ1 I hI.1, ?_⟩
  intro t ht x y
  have htrue : ∀ u, 0 < u → ∀ z v : Euc d,
      ‖exactScore I.prior u z - exactScore I.prior u v‖ ≤
        C * ((d : ℝ) / u + (d : ℝ) / u ^ 2) * ‖z - v‖ := by
    intro u hu z v
    simpa only [mul_one] using (hI.2 u hu z v).1
  have happrox : ∀ u, 0 < u → ∀ z v : Euc d,
      ‖I.field u z - I.field u v‖ ≤ C * ((d : ℝ) / u + (d : ℝ) / u ^ 2) * ‖z - v‖ := by
    intro u hu z v
    simpa only [mul_one] using (hI.2 u hu z v).2
  have ht' := variance_modulus_dilate hδ (exactScore I.prior) htrue ht x y
  have ha' := variance_modulus_dilate hδ I.field happrox ht x y
  change ‖exactScore (Cloud.dilate (Real.sqrt δ) I.prior) t x -
      exactScore (Cloud.dilate (Real.sqrt δ) I.prior) t y‖ ≤ _ ∧ _
  have he z : exactScore (Cloud.dilate (Real.sqrt δ) I.prior) t z =
      Cloud.dilateField (Real.sqrt δ) (exactScore I.prior) t z := by
    rw [Cloud.exactScore_dilate (Real.sqrt_pos.mpr hδ) ht]
    rfl
  rw [he x, he y]
  exact ⟨ht', ha'⟩

theorem unitDilationInput_allTimePointwiseBoth {d : ℕ} (hd : 1 ≤ d) {δ esc C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (I : Input d d 1 esc)
    (hI : I ∈ allTimePointwiseBothScoresClass d d 1 esc C) :
    unitDilationInput hd hδ hδ1 I ∈ allTimePointwiseBothScoresClass d d δ esc C :=
  ⟨unitDilationInput_allTimePointwise hd hδ hδ1 I hI.1,
    unitDilationInput_allTimeBoth hd hδ hδ1 I hI.2⟩

end DiffusionLower.CurrentManuscript
