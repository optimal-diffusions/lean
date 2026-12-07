import DiffusionLower.Main.RevisedEmbeddingGeometry
import DiffusionLower.Model.RevisedPromises

/-!
# Literal zero padding for the current Section 6

At every positive variance the inactive coordinates have the exact Gaussian
score. No rescaling of variance or of the local error tolerance takes place.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace DiffusionLower.RevisedPadding
noncomputable section

open DiffusionLower.Dense (embeddedPrior embeddedField padding projection norm_padding
  projection_padding localVariance localPoint exactScore_embeddedPrior
  norm_sub_padding_sq measurable_embeddedField embeddedField_energy_identity
  isProbabilityMeasure_embeddedPrior)

variable {m d : ℕ} {D δ esc : ℝ}

def intrinsicApproxScoreClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | IsSmoothField d I.field ∧ SpatialLipschitzOn δ (C*D/δ) I.field}

def intrinsicBothScoresClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | I ∈ intrinsicApproxScoreClass d D δ esc C ∧
    SpatialLipschitzOn δ (C*D/δ) (exactScore I.prior)}

def fitsBall (I : Input m m δ esc) : Prop :=
  ∀ᵐ y ∂I.prior, ‖y‖ ≤ Real.sqrt (δ*(m:ℝ))

theorem local_memLp (I : Input m m δ esc) (hI : fitsBall I) :
    MemLp id 2 I.prior := MemLp.of_bound (by fun_prop) _ hI

theorem projection_target (hmd : m ≤ d) (hδ : 0 < δ)
    (I : Input m m δ esc) :
    (smoothed (embeddedPrior hmd 1 I.prior) δ).map (projection hmd) = I.target := by
  have h := Dense.smoothed_map_localPoint hmd zero_lt_one hδ I.prior
  have he : localPoint hmd 1 = (projection hmd : Euc d → Euc m) := by
    funext x
    simp only [localPoint, inv_one, one_smul]
  rw [he] at h
  simpa only [localVariance,one_pow,div_one,Input.target] using h

def paddedInput (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I) :
    Input d D δ esc := by
  let ν := embeddedPrior hmd 1 I.prior
  let s := embeddedField hmd 1 I.field
  let R := Real.sqrt (δ*(m:ℝ))
  let _ := isProbabilityMeasure_embeddedPrior hmd (1:ℝ) I.prior
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hR : 0 < R := Real.sqrt_pos.2 (mul_pos hδ hm')
  have hR2 : R^2 = δ*(m:ℝ) := Real.sq_sqrt (mul_nonneg hδ.le hm'.le)
  have hv : ∀ᵐ y ∂ν, ‖y‖ ≤ R := by
    unfold ν embeddedPrior
    apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2
    filter_upwards [hI] with y hy
    simpa only [one_smul,norm_padding] using hy
  have hMoment : R^2 ≤ (d:ℝ) := by
    rw [hR2]
    exact (mul_le_of_le_one_left hm'.le hδ').trans (by exact_mod_cast hmd)
  have hCover : R^2/δ ≤ D := by rw [hR2, mul_comm, mul_div_cancel_right₀ _ hδ.ne']; exact hmD
  refine ⟨ν,s,isAdmissiblePrior_of_ae_norm_le ν hδ hD hR hv hMoment hCover, ?_⟩
  refine ⟨measurable_embeddedField hmd 1 I.field I.field_ok.measurable,fun t ht => ?_⟩
  have htransport := embeddedField_energy_identity hmd zero_lt_one (hδ.trans_le ht)
    I.prior (local_memLp I hI) I.field I.field_ok.measurable
  have he := I.field_ok.score_error t ht
  change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore ν t x‖^2)
    ∂smoothed ν t) ≤ _
  exact htransport.trans_le (by simpa only [localVariance,one_pow,div_one] using he)

private theorem projection_energy (hmd : m ≤ d) (x : Euc d) :
    ‖projection hmd x‖^2 + ‖x-padding hmd (projection hmd x)‖^2 = ‖x‖^2 := by
  have h := norm_sub_padding_sq hmd (1:ℝ) x (0:Euc m)
  simpa only [map_zero,smul_zero,sub_zero] using h.symm

private theorem norm_sq_pad_add (hmd : m ≤ d) (a : Euc m) (b : Euc d)
    (hb : projection hmd b = 0) :
    ‖padding hmd a + b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  have h := projection_energy hmd (padding hmd a + b)
  rw [map_add,projection_padding,hb,add_zero,add_sub_cancel_left] at h
  exact h.symm

theorem spatial_pad (hmd : m ≤ d) (hδ : 0 < δ) {B : ℝ}
    (hB : δ⁻¹ ≤ B) (s : Field m) (hs : SpatialLipschitzOn δ B s) :
    SpatialLipschitzOn δ B (embeddedField hmd 1 s) := by
  intro t ht x y
  have ht0 : 0 < t := hδ.trans_le ht
  have hB0 : 0 ≤ B := (inv_nonneg.mpr hδ.le).trans hB
  let a := s t (projection hmd x)-s t (projection hmd y)
  let b := -t⁻¹ • ((x-y)-padding hmd (projection hmd (x-y)))
  have hb : projection hmd b = 0 := by simp [b,map_sub]
  have hsum : embeddedField hmd 1 s t x-embeddedField hmd 1 s t y = padding hmd a+b := by
    simp only [embeddedField,ite_eq_left ht0,localVariance,localPoint,one_pow,div_one,
      inv_one,one_smul,a,b,map_sub,smul_sub,neg_smul]
    abel
  have ha : ‖a‖ ≤ B*‖projection hmd (x-y)‖ := by
    rw [map_sub]
    exact hs t ht _ _
  have hbl : ‖b‖ ≤ B*‖(x-y)-padding hmd (projection hmd (x-y))‖ := by
    rw [show ‖b‖ = t⁻¹ * ‖(x-y)-padding hmd (projection hmd (x-y))‖ by
      dsimp [b]
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr ht0)]]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hδ ht).trans hB) (norm_nonneg _)
  rw [hsum]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).1
  calc
    _ = ‖a‖^2+‖b‖^2 := norm_sq_pad_add hmd a b hb
    _ ≤ (B*‖projection hmd (x-y)‖)^2+(B*‖(x-y)-padding hmd (projection hmd (x-y))‖)^2 :=
      add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).2 ha)
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).2 hbl)
    _ = _ := by simp only [mul_pow,←mul_add,projection_energy]

theorem paddedInput_mem_approx (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1 ≤ C) (hp : I ∈ revisedApproxScoreClass m m δ esc C) :
    paddedInput hmd hm hδ hδ' hD hmD I hI ∈ intrinsicApproxScoreClass d D δ esc C := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hb : δ⁻¹ ≤ C*(m:ℝ)/δ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
  refine ⟨isSmoothField_embeddedField hmd zero_lt_one hp.1,?_⟩
  intro t ht x y
  apply (spatial_pad hmd hδ hb I.field hp.2 t ht x y).trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmD (zero_le_one.trans hC)) hδ.le)
    (norm_nonneg _)

theorem paddedInput_mem_both (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (I : Input m m δ esc) (hI : fitsBall I)
    {C : ℝ} (hC : 1 ≤ C) (hp : I ∈ revisedBothScoresClass m m δ esc C) :
    paddedInput hmd hm hδ hδ' hD hmD I hI ∈ intrinsicBothScoresClass d D δ esc C := by
  refine ⟨paddedInput_mem_approx hmd hm hδ hδ' hD hmD I hI hC hp.1,?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hb : δ⁻¹ ≤ C*(m:ℝ)/δ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
  intro t ht x y
  have ht0 := hδ.trans_le ht
  have he (z : Euc d) : exactScore (embeddedPrior hmd 1 I.prior) t z =
      embeddedField hmd 1 (exactScore I.prior) t z := by
    rw [exactScore_embeddedPrior hmd zero_lt_one ht0 I.prior (local_memLp I hI)]
    simp only [embeddedField,ite_eq_left ht0]
  change ‖exactScore (embeddedPrior hmd 1 I.prior) t x-
    exactScore (embeddedPrior hmd 1 I.prior) t y‖ ≤ _
  rw [he x,he y]
  apply (spatial_pad hmd hδ hb _ hp.2 t ht x y).trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmD (zero_le_one.trans hC)) hδ.le)
    (norm_nonneg _)

end
end DiffusionLower.RevisedPadding
