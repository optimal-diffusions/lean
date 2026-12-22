import DiffusionLower.CurrentManuscript.TailRegularity

/-! The literal tail prior and its sharp positive-time modulus in ambient dimension. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript
open _root_.DiffusionLower.Dense Revision20261203

private theorem projection_energy_at {m d : ℕ} (hmd : m ≤ d) (x : Euc d) :
    ‖projection hmd x‖^2+‖x-padding hmd (projection hmd x)‖^2=‖x‖^2 := by
  have h := norm_sub_padding_sq hmd (1:ℝ) x (0:Euc m)
  simpa only [map_zero,smul_zero,sub_zero] using h.symm

theorem embeddedField_spatial_at {m d : ℕ} (hmd : m ≤ d) {t B : ℝ} (ht : 0 < t)
    (hB : t⁻¹ ≤ B) (s : Field m)
    (hs : ∀ x y, ‖s t x-s t y‖ ≤ B*‖x-y‖) (x y : Euc d) :
    ‖embeddedField hmd 1 s t x-embeddedField hmd 1 s t y‖ ≤ B*‖x-y‖ := by
  have hB0 : 0 ≤ B := (inv_nonneg.mpr ht.le).trans hB
  let a := s t (projection hmd x)-s t (projection hmd y)
  let b := -t⁻¹ • ((x-y)-padding hmd (projection hmd (x-y)))
  have hb : projection hmd b=0 := by simp [b,map_sub]
  have hsum : embeddedField hmd 1 s t x-embeddedField hmd 1 s t y=padding hmd a+b := by
    simp only [embeddedField,ite_eq_left ht,localVariance,localPoint,one_pow,div_one,
      inv_one,one_smul,a,b,map_sub,smul_sub,neg_smul]
    abel
  have hnorm : ‖padding hmd a+b‖^2=‖a‖^2+‖b‖^2 := by
    have h := projection_energy_at hmd (padding hmd a+b)
    rw [map_add,projection_padding,hb,add_zero,add_sub_cancel_left] at h
    exact h.symm
  have ha : ‖a‖ ≤ B*‖projection hmd (x-y)‖ := by
    rw [map_sub]
    exact hs _ _
  have hbl : ‖b‖ ≤ B*‖(x-y)-padding hmd (projection hmd (x-y))‖ := by
    dsimp [b]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  rw [hsum]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp
  rw [hnorm]
  calc
    _ ≤ (B*‖projection hmd (x-y)‖)^2+(B*‖(x-y)-padding hmd (projection hmd (x-y))‖)^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (norm_nonneg _) hbl 2)
    _ = _ := by rw [mul_pow,mul_pow,← mul_add,projection_energy_at,mul_pow]

def currentTailPrior {d : ℕ} (hd : 1 ≤ d) (δ R β w : ℝ) : Measure (Euc d) :=
  embeddedPrior hd 1 (compactModelPrior
    (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) 1)

theorem isProbabilityMeasure_currentTailPrior {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) : IsProbabilityMeasure (currentTailPrior hd δ R β w) := by
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ hβ' hw hw'
  let := compactModelPrior_probability (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) 1
  exact isProbabilityMeasure_embeddedPrior hd 1 _

theorem currentTailPrior_ae_norm {d : ℕ} (hd : 1 ≤ d) (δ R β w : ℝ) :
    ∀ᵐ y ∂currentTailPrior hd δ R β w, ‖y‖ ≤ R := by
  unfold currentTailPrior embeddedPrior
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [currentTailModelPrior_ae_norm (R := R) (ell := Real.sqrt δ/8) (β := β) (w := w)
    (show 0 ≤ Real.sqrt δ/4 by positivity)] with y hy
  simpa only [one_smul,norm_padding] using hy

theorem currentTailPrior_score_smooth {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) : IsSmoothField d (exactScore (currentTailPrior hd δ R β w)) := by
  let := isProbabilityMeasure_currentTailPrior hd hδ haR hβ hβ' hw hw'
  exact exactScore_joint_smooth_of_bounded_prior _ (currentTailPrior_ae_norm hd δ R β w)

theorem currentTailPrior_score_lipschitz {d : ℕ} (hd : 1 ≤ d) {δ R β w t : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (x y : Euc d) :
    ‖exactScore (currentTailPrior hd δ R β w) t x-exactScore (currentTailPrior hd δ R β w) t y‖ ≤
      (129/t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))))*‖x-y‖ := by
  let μ := currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w
  let π := compactModelPrior μ 1
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ.le hβ' hw hw'
  let := compactModelPrior_probability μ 1
  have hπ : MemLp id 2 π := compact_model_memLp μ 1
    (currentTailScalarLaw_ae_mem_nonneg (by positivity))
  have he (z : Euc d) : exactScore (currentTailPrior hd δ R β w) t z =
      embeddedField hd 1 (exactScore π) t z := by
    rw [currentTailPrior,exactScore_embeddedPrior hd zero_lt_one ht _ hπ]
    rw [embeddedField,ite_eq_left ht]
  rw [he x,he y]
  apply embeddedField_spatial_at hd ht ?_ _ (currentTailModelScore_lipschitz hδ haR ht hJ hβ hβ' hlogβ hw hw')
  have hv : 0 ≤ min (t/δ) (Real.log (R/(Real.sqrt δ/4))) :=
    le_min (div_nonneg ht.le hδ.le) (zero_le_one.trans hJ)
  rw [div_eq_mul_inv]
  nlinarith [inv_pos.mpr ht]

end DiffusionLower.CurrentManuscript
