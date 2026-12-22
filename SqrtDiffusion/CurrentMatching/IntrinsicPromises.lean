import DiffusionLower.CurrentManuscript.Classes
import DiffusionLower.Main.RevisedPadding

/-! Exact all-positive-time promises retained by literal zero padding. -/
noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open RevisedPadding
open DiffusionLower.Dense (embeddedPrior embeddedField padding projection localVariance localPoint projection_padding)
variable {m d : ℕ} {D δ esc : ℝ}

theorem paddedInput_allTimeScoreError (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I)
    (h : AllTimeScoreError I) : AllTimeScoreError (paddedInput hmd hm hδ hδ1 hD hmD I hI) := by
  intro t ht
  have he := Dense.embeddedField_energy_identity hmd zero_lt_one ht I.prior
    (local_memLp I hI) I.field I.field_ok.measurable
  change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
    (‖embeddedField hmd 1 I.field t x-exactScore (embeddedPrior hmd 1 I.prior) t x‖^2)
    ∂smoothed (embeddedPrior hmd 1 I.prior) t) ≤ _
  exact he.trans_le (by simpa only [Dense.localVariance,one_pow,div_one] using h t ht)

theorem paddedInput_allTimePointwiseScore (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I)
    (h : AllTimePointwiseScore I) : AllTimePointwiseScore (paddedInput hmd hm hδ hδ1 hD hmD I hI) := by
  intro t ht x
  change Real.sqrt t * ‖embeddedField hmd 1 I.field t x-
    exactScore (embeddedPrior hmd 1 I.prior) t x‖ ≤ esc
  rw [Dense.embeddedField_error hmd zero_lt_one ht I.prior (local_memLp I hI),norm_smul,
    Dense.norm_padding]
  simpa only [inv_one,norm_one,one_mul,Dense.localVariance,one_pow,div_one] using
    h t ht (Dense.localPoint hmd 1 x)

private theorem projection_energy_at (hmd : m ≤ d) (x : Euc d) :
    ‖projection hmd x‖^2+‖x-padding hmd (projection hmd x)‖^2 = ‖x‖^2 := by
  have h := Dense.norm_sub_padding_sq hmd (1:ℝ) x (0:Euc m)
  simpa only [map_zero,smul_zero,sub_zero] using h.symm

private theorem norm_sq_pad_add_at (hmd : m ≤ d) (a : Euc m) (b : Euc d)
    (hb : projection hmd b = 0) : ‖padding hmd a+b‖^2 = ‖a‖^2+‖b‖^2 := by
  have h := projection_energy_at hmd (padding hmd a+b)
  rw [map_add,Dense.projection_padding,hb,add_zero,add_sub_cancel_left] at h
  exact h.symm

theorem spatial_pad_at (hmd : m ≤ d) {t B : ℝ} (ht0 : 0 < t)
    (hB : t⁻¹ ≤ B) (s : Field m)
    (hs : ∀ x y, ‖s t x-s t y‖ ≤ B*‖x-y‖) (x y : Euc d) :
    ‖embeddedField hmd 1 s t x-embeddedField hmd 1 s t y‖ ≤ B*‖x-y‖ := by
  have hB0 : 0 ≤ B := (inv_nonneg.mpr ht0.le).trans hB
  let a := s t (projection hmd x)-s t (projection hmd y)
  let b := -t⁻¹ • ((x-y)-padding hmd (projection hmd (x-y)))
  have hb : projection hmd b = 0 := by simp [b,map_sub]
  have hsum : embeddedField hmd 1 s t x-embeddedField hmd 1 s t y = padding hmd a+b := by
    simp only [embeddedField,ite_eq_left ht0,localVariance,localPoint,one_pow,div_one,
      inv_one,one_smul,a,b,map_sub,smul_sub,neg_smul]
    abel
  have ha : ‖a‖ ≤ B*‖projection hmd (x-y)‖ := by
    rw [map_sub]
    exact hs _ _
  have hbl : ‖b‖ ≤ B*‖(x-y)-padding hmd (projection hmd (x-y))‖ := by
    rw [show ‖b‖ = t⁻¹ * ‖(x-y)-padding hmd (projection hmd (x-y))‖ by
      dsimp [b]
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr ht0)]]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  rw [hsum]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).1
  calc
    _ = ‖a‖^2+‖b‖^2 := norm_sq_pad_add_at hmd a b hb
    _ ≤ (B*‖projection hmd (x-y)‖)^2+(B*‖(x-y)-padding hmd (projection hmd (x-y))‖)^2 :=
      add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).2 ha)
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).2 hbl)
    _ = _ := by simp only [mul_pow,←mul_add,projection_energy_at]

theorem paddedInput_intrinsic_modulus (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1 ≤ C) (h : AllTimePairedLipschitz m δ C (exactScore I.prior) I.field) :
    ∀ t > 0, ∀ x y : Euc d,
      ‖exactScore (paddedInput hmd hm hδ hδ1 hD hmD I hI).prior t x-
        exactScore (paddedInput hmd hm hδ hδ1 hD hmD I hI).prior t y‖ ≤
        C*(D/t+D*δ/t^2)*‖x-y‖ ∧
      ‖(paddedInput hmd hm hδ hδ1 hD hmD I hI).field t x-
        (paddedInput hmd hm hδ hδ1 hD hmD I hI).field t y‖ ≤ C*(D/t+D*δ/t^2)*‖x-y‖ := by
  intro t ht x y
  let B := C*((m:ℝ)/t+(m:ℝ)*δ/t^2)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hbase : t⁻¹ ≤ B := by
    have hCd : 1 ≤ C*(m:ℝ) := by nlinarith
    have hmain := div_le_div_of_nonneg_right hCd ht.le
    have hrem : 0 ≤ C*((m:ℝ)*δ/t^2) := by positivity
    rw [← one_div]
    calc
      _ ≤ C*(m:ℝ)/t+C*((m:ℝ)*δ/t^2) := hmain.trans (le_add_of_nonneg_right hrem)
      _ = B := by dsimp only [B]; ring
  have hBD : B ≤ C*(D/t+D*δ/t^2) := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    exact add_le_add (div_le_div_of_nonneg_right hmD ht.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmD hδ.le) (sq_nonneg t))
  have hs (z : Euc d) : exactScore (embeddedPrior hmd 1 I.prior) t z =
      embeddedField hmd 1 (exactScore I.prior) t z := by
    rw [Dense.exactScore_embeddedPrior hmd zero_lt_one ht I.prior (local_memLp I hI)]
    simp only [embeddedField,ite_eq_left ht]
  change ‖exactScore (embeddedPrior hmd 1 I.prior) t x-
      exactScore (embeddedPrior hmd 1 I.prior) t y‖ ≤ _ ∧
    ‖embeddedField hmd 1 I.field t x-embeddedField hmd 1 I.field t y‖ ≤ _
  rw [hs x,hs y]
  exact ⟨(spatial_pad_at hmd ht hbase _ (fun a b => (h t ht a b).1) x y).trans
    (mul_le_mul_of_nonneg_right hBD (norm_nonneg _)),
    (spatial_pad_at hmd ht hbase _ (fun a b => (h t ht a b).2) x y).trans
    (mul_le_mul_of_nonneg_right hBD (norm_nonneg _))⟩

theorem paddedInput_allTimeBoth (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (hDd : D ≤ d) (I : Input m m δ esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1 ≤ C) (h : I ∈ allTimeBothScoresClass m m δ esc C) :
    paddedInput hmd hm hδ hδ1 hD hmD I hI ∈ allTimeBothScoresClass d D δ esc C := by
  refine ⟨paddedInput_allTimeScoreError hmd hm hδ hδ1 hD hmD I hI h.1,?_⟩
  intro t ht x y
  have hb : C*(D/t+D*δ/t^2) ≤ C*((d:ℝ)/t+(d:ℝ)*δ/t^2) := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    exact add_le_add (div_le_div_of_nonneg_right hDd ht.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDd hδ.le) (sq_nonneg t))
  have hp := paddedInput_intrinsic_modulus hmd hm hδ hδ1 hD hmD I hI hC h.2 t ht x y
  exact ⟨hp.1.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),
    hp.2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

theorem paddedInput_allTimePointwiseBoth (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (hDd : D ≤ d) (I : Input m m δ esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1 ≤ C) (h : I ∈ allTimePointwiseBothScoresClass m m δ esc C) :
    paddedInput hmd hm hδ hδ1 hD hmD I hI ∈ allTimePointwiseBothScoresClass d D δ esc C :=
  ⟨paddedInput_allTimePointwiseScore hmd hm hδ hδ1 hD hmD I hI h.1,
    paddedInput_allTimeBoth hmd hm hδ hδ1 hD hmD hDd I hI hC h.2⟩

end DiffusionLower.CurrentManuscript
