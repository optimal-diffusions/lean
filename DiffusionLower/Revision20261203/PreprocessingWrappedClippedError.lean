import DiffusionLower.Revision20261203.PreprocessingWrappedBridgeDerivatives

/-! Deterministic oracle assembly and genuine one-label dependence for
the actual wrapped Gaussian-gated physical prior. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped BigOperators ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {r m : ℕ}

def wrappedLocalRatio (c : I → Euc r) (i : I) (A : Euc r → ℝ)
    {n : ℕ} (U : Fin n → Fin m → ℝ) (ell v t : ℝ) (q : Euc (r+m)) : ℝ :=
  let p := physicalBlockSplit r m q
  1+wrappedPublicLabelPosterior c p.1 t i * trueWrappedBridgeGate (c i) p.1 t A *
    (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t p.2-1)

theorem wrapped_single_ratio_is_literal_local_ratio (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v t : ℝ)
    (q : Euc (r+m)) (i : I) :
    wrappedPhysicalFieldRatio c (wrappedSingleLabelGate A i) n U ell v t q =
      wrappedLocalRatio c i (A i) (U i) ell v t q := by
  unfold wrappedPhysicalFieldRatio wrappedLocalRatio
  dsimp only
  rw [Finset.sum_eq_single i]
  · simp [wrappedSingleLabelGate]
  · intro j _ h
    simp [wrappedSingleLabelGate,h,trueWrappedBridgeGate_zero]
  · simp

theorem wrapped_single_correction_is_literal_local (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v t : ℝ)
    (q : Euc (r+m)) (i : I) :
    wrappedSingleLabelCorrection c A n U ell v t q i =
      gradient (fun q' => log (wrappedLocalRatio c i (A i) (U i) ell v t q')) q := by
  simp_rw [wrappedSingleLabelCorrection,wrapped_single_ratio_is_literal_local_ratio]

def wrappedPublicActiveLabel (c : I → Euc r) (t : ℝ) (z : Euc r) : Option I :=
  if h : ∃ i, 2/3 < wrappedPublicLabelPosterior c z t i then
    some (Classical.choose h)
  else none

omit [DecidableEq I] in
theorem wrappedPublicActiveLabel_eq_some [Nonempty I] (c : I → Euc r)
    {t : ℝ} (ht : 0<t) (z : Euc r) (i : I) :
    wrappedPublicActiveLabel c t z=some i ↔ 2/3 < wrappedPublicLabelPosterior c z t i := by
  unfold wrappedPublicActiveLabel
  split
  · rename_i h
    have hChoose := Classical.choose_spec h
    constructor
    · intro H
      rwa [Option.some.inj H] at hChoose
    · intro H
      exact congrArg some (wrappedPublicLabelPosterior_gtHalf_unique c z ht
        (by linarith) (by linarith))
  · rename_i h
    constructor
    · intro H
      cases H
    · intro H
      exact (h ⟨i,H⟩).elim

variable [Nonempty I]

theorem wrapped_clipped_oracle_eq_single_when_active
    (b : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v T eps : ℝ)
    (seen : Finset I) {t : ℝ} (ht : 0<t) (q : Euc (r+m)) (i : I)
    (h : 2/3 < wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i) :
    wrappedClippedOracle b c A n U ell v T eps seen t q =
      b t q + wrappedTimeGate T t •
        (if i∈seen then wrappedResponsibilityGate (wrappedPublicLabelPosterior c
          (physicalBlockSplit r m q).1 t i) • wrappedScoreClip t eps
          (wrappedSingleLabelCorrection c A n U ell v t q i) else 0) := by
  unfold wrappedClippedOracle
  congr 2
  let w := fun j => wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t j
  let F := fun j => wrappedResponsibilityGate (w j) •
    wrappedScoreClip t eps (wrappedSingleLabelCorrection c A n U ell v t q j)
  change ∑ j ∈ seen, F j = if i∈seen then F i else 0
  have hOff (j : I) (hji : j≠i) : F j=0 := by
    have H : w j≤2/3 := by
      by_contra! H
      have hJ : 1/2<w j := by linarith only [H]
      have hI : 1/2<w i := by have H : 2/3<w i:=h; linarith only [H]
      exact hji (wrappedPublicLabelPosterior_gtHalf_unique c (physicalBlockSplit r m q).1 ht hJ hI)
    unfold F
    rw [wrappedResponsibilityGate_zero H,zero_smul]
  by_cases hi : i∈seen
  · rw [ite_eq_left hi,Finset.sum_eq_single_of_mem i hi (fun j _ hj => hOff j hj)]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero (fun j hj => hOff j (fun h => hi (h ▸ hj)))

omit [Nonempty I] in
theorem wrapped_clipped_oracle_eq_public_off_active
    (b : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v T eps : ℝ)
    (seen : Finset I) (t : ℝ) (q : Euc (r+m))
    (h : ∀ i, wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i≤2/3) :
    wrappedClippedOracle b c A n U ell v T eps seen t q=b t q := by
  unfold wrappedClippedOracle
  have H : (∑ i ∈ seen, wrappedResponsibilityGate (wrappedPublicLabelPosterior c
      (physicalBlockSplit r m q).1 t i) • wrappedScoreClip t eps
        (wrappedSingleLabelCorrection c A n U ell v t q i))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [wrappedResponsibilityGate_zero (h i),zero_smul]
  rw [H,smul_zero,add_zero]

private theorem wrapped_scale_factor_le_one (T t w : ℝ) :
    0 ≤ wrappedTimeGate T t*wrappedResponsibilityGate w ∧
      wrappedTimeGate T t*wrappedResponsibilityGate w≤1 := by
  unfold wrappedTimeGate wrappedResponsibilityGate
  have h₀ := Dense.cutoff_nonneg (2*t)
  have h₁ := Dense.cutoff_nonneg (3-t/T)
  have h₂ := Dense.cutoff_nonneg (12*w-7)
  have hu := mul_le_of_le_one_right h₀ (Dense.cutoff_le_one (3-t/T))
  exact ⟨mul_nonneg (mul_nonneg h₀ h₁) h₂,by
    exact (mul_le_of_le_one_right (mul_nonneg h₀ h₁) (Dense.cutoff_le_one _)).trans
      (hu.trans (Dense.cutoff_le_one _))⟩

/-- The exact source-dependent field is pointwise accurate if its actual
ambient correction obeys the two estimates needed in the window, and
both true and single-label corrections are small at late times. -/
theorem wrapped_clipped_oracle_normalized_error
    (b s : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v : ℝ)
    {T t eps : ℝ} (hT : 0<T) (ht : 1≤t) (he : 0<eps) (q : Euc (r+m))
    (hEarly : t≤T →
      (∃ i, 3/4≤wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i ∧
        sqrt t*‖wrappedSingleLabelCorrection c A n U ell v t q i-(s t q-b t q)‖≤eps/2) ∨
      (sqrt t*‖s t q-b t q‖≤eps/2 ∧ ∀ i,
        sqrt t*‖wrappedSingleLabelCorrection c A n U ell v t q i‖≤eps/2))
    (hLate : T<t → sqrt t*‖s t q-b t q‖≤eps/2 ∧ ∀ i,
        sqrt t*‖wrappedSingleLabelCorrection c A n U ell v t q i‖≤eps/2) :
    sqrt t*‖wrappedClippedOracle b c A n U ell v T eps Finset.univ t q-s t q‖≤eps := by
  let φ := fun i => wrappedSingleLabelCorrection c A n U ell v t q i
  let w := fun i => wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i
  have ht' : 0<t := by linarith
  have low (h : sqrt t*‖s t q-b t q‖≤eps/2 ∧ ∀ i,sqrt t*‖φ i‖≤eps/2) :
      sqrt t*‖wrappedClippedOracle b c A n U ell v T eps Finset.univ t q-s t q‖≤eps := by
    by_cases H : ∃ i, 2/3<w i
    · obtain ⟨i,hi⟩ := H
      let e := wrappedTimeGate T t*wrappedResponsibilityGate (w i)
      rw [wrapped_clipped_oracle_eq_single_when_active b c A n U ell v T eps Finset.univ ht' q i hi,
        ite_eq_left (Finset.mem_univ i),smul_smul]
      change sqrt t*‖b t q+e • wrappedScoreClip t eps (φ i)-s t q‖≤_
      rw [show b t q+e • wrappedScoreClip t eps (φ i)-s t q =
        (b t q-s t q)+e • wrappedScoreClip t eps (φ i) by abel]
      have hClip : ‖e • wrappedScoreClip t eps (φ i)‖ ≤ ‖φ i‖ := by
        obtain ⟨hp,hp'⟩ := wrapped_scale_factor_le_one T t (w i)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
        exact (mul_le_of_le_one_left (norm_nonneg _) hp').trans (wrappedScoreClip_norm_le t eps _)
      have hN := add_le_add_right hClip ‖b t q-s t q‖
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hN) (sqrt_nonneg t)).trans ?_
      rw [mul_add,norm_sub_rev (b t q) (s t q)]
      linarith only [h.1,h.2 i]
    · rw [wrapped_clipped_oracle_eq_public_off_active b c A n U ell v T eps Finset.univ t q
        (fun i => le_of_not_gt (fun h => H ⟨i,h⟩)),norm_sub_rev]
      linarith only [h.1,he]
  by_cases H : t≤T
  · rcases hEarly H with ⟨i,hi,hP⟩ | h
    · rw [wrapped_clipped_oracle_eq_single_when_active b c A n U ell v T eps Finset.univ ht' q i
        (by linarith only [hi]),ite_eq_left (Finset.mem_univ i),wrappedResponsibilityGate_one hi,
        wrappedTimeGate_one hT ht H,one_smul,one_smul]
      change sqrt t*‖b t q+wrappedScoreClip t eps (φ i)-s t q‖≤_
      rw [show b t q+wrappedScoreClip t eps (φ i)-s t q=
        (wrappedScoreClip t eps (φ i)-φ i)+(φ i-(s t q-b t q)) by abel]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sqrt_nonneg t)).trans ?_
      rw [mul_add]
      linarith only [wrappedScoreClip_error ht' he (φ i),hP]
    · exact low h
  · exact low (hLate (lt_of_not_ge H))

end
end DiffusionLower.Revision20261203
