import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientScore
import DiffusionLower.Revision20261203.PreprocessingLabelGeometry
import DiffusionLower.Dense.Grid

/-! Exact score and clipping functions of the wrapped labeled construction.
The time and responsibility cutoffs use a fixed smooth transition.
Deterministic oracle masking retains only the actual selected private
label, including at queried scales below terminal time. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

omit [Nonempty I] in
theorem wrappedPublicLabelPosterior_eq_publicLabelWeight (c : I → Euc r) (z : Euc r)
    {t : ℝ} (ht : 0 < t) (i : I) :
    wrappedPublicLabelPosterior c z t i = publicLabelWeight c t z i := by
  unfold wrappedPublicLabelPosterior publicLabelWeight gaussianKernel
  rw [← Finset.mul_sum,mul_div_mul_left]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem wrappedPublicLabelPosterior_gtHalf_unique (c : I → Euc r) (z : Euc r)
    {t : ℝ} (ht : 0<t) {i j : I} (hi : 1/2<wrappedPublicLabelPosterior c z t i)
    (hj : 1/2<wrappedPublicLabelPosterior c z t j) : i=j := by
  classical
  by_contra h
  have H : wrappedPublicLabelPosterior c z t i+wrappedPublicLabelPosterior c z t j ≤ 1 := by
    rw [← wrappedPublicLabelPosterior_sum c z ht,← Finset.sum_pair h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => wrappedPublicLabelPosterior_nonnegative c z ht k)
  linarith

def wrappedResponsibilityGate (w : ℝ) : ℝ := Dense.cutoff (12*w-7)
def wrappedTimeGate (T t : ℝ) : ℝ := Dense.cutoff (2*t)*Dense.cutoff (3-t/T)
def wrappedScoreClipGate (B : ℝ) : ℝ := Dense.cutoff ((16*B+2)/3)

theorem wrappedResponsibilityGate_zero {w : ℝ} (h : w≤2/3) :
    wrappedResponsibilityGate w=0 := Dense.cutoff_of_le_one (by linarith)

theorem wrappedResponsibilityGate_one {w : ℝ} (h : 3/4≤w) :
    wrappedResponsibilityGate w=1 := Dense.cutoff_of_two_le (by linarith)

theorem wrappedTimeGate_zero {T t : ℝ} (hT : 0<T) (h : t≤1/2 ∨ 2*T≤t) :
    wrappedTimeGate T t=0 := by
  unfold wrappedTimeGate
  rcases h with h | h
  · rw [Dense.cutoff_of_le_one (by linarith : 2*t≤1),zero_mul]
  · have H : 2≤t/T := (le_div_iff₀ hT).2 h
    rw [Dense.cutoff_of_le_one (by linarith : 3-t/T≤1),mul_zero]

theorem wrappedTimeGate_one {T t : ℝ} (hT : 0<T) (h : 1≤t) (h' : t≤T) :
    wrappedTimeGate T t=1 := by
  unfold wrappedTimeGate
  have H : t/T≤1 := (div_le_iff₀ hT).2 (by simpa using h')
  rw [Dense.cutoff_of_two_le (by linarith : 2≤2*t),Dense.cutoff_of_two_le (by linarith : 2≤3-t/T),one_mul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def wrappedScoreClip (t eps : ℝ) (v : X) : X :=
  wrappedScoreClipGate (t*‖v‖^2/eps^2) • v

theorem wrappedScoreClip_zero {t eps : ℝ} (ht : 0<t) (he : 0<eps) (v : X)
    (h : sqrt t*‖v‖≤eps/4) : wrappedScoreClip t eps v=0 := by
  have H := (sq_le_sq₀ (mul_nonneg (sqrt_nonneg t) (norm_nonneg v)) (by positivity : 0≤eps/4)).2 h
  rw [mul_pow,sq_sqrt ht.le,div_pow] at H
  have H' : t*‖v‖^2/eps^2 ≤ 1/16 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).2
    nlinarith only [H]
  unfold wrappedScoreClip wrappedScoreClipGate
  rw [Dense.cutoff_of_le_one (by linarith : (16*(t*‖v‖^2/eps^2)+2)/3≤1),zero_smul]

theorem wrappedScoreClip_norm_le (t eps : ℝ) (v : X) :
    ‖wrappedScoreClip t eps v‖≤‖v‖ := by
  unfold wrappedScoreClip wrappedScoreClipGate
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Dense.cutoff_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Dense.cutoff_le_one _)

theorem wrappedScoreClip_error {t eps : ℝ} (ht : 0<t) (he : 0<eps) (v : X) :
    sqrt t*‖wrappedScoreClip t eps v-v‖≤eps/2 := by
  let b := t*‖v‖^2/eps^2
  by_cases h : 1/4≤b
  · have h1 : wrappedScoreClipGate b=1 := Dense.cutoff_of_two_le (by linarith)
    change sqrt t*‖wrappedScoreClipGate b • v-v‖≤eps/2
    rw [h1,one_smul,sub_self,norm_zero,mul_zero]
    positivity
  · have H : t*‖v‖^2≤eps^2/4 := by
      have H := (div_lt_iff₀ (sq_pos_of_pos he)).1 (lt_of_not_ge h)
      linarith only [H]
    have hRes : sqrt t*‖v‖≤eps/2 := by
      apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg t) (norm_nonneg v)) (by positivity : 0≤eps/2)).1
      rw [mul_pow,sq_sqrt ht.le,div_pow]
      nlinarith only [H]
    let g := wrappedScoreClipGate b
    have hg0 : 0≤g := Dense.cutoff_nonneg _
    have hg1 : g≤1 := Dense.cutoff_le_one _
    change sqrt t*‖g • v-v‖≤_
    rw [show g • v-v=(g-1) • v by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hg1)]
    calc
      _ ≤ sqrt t*‖v‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hg0])) (sqrt_nonneg _)
      _ ≤ _ := hRes

variable [DecidableEq I]

def wrappedSingleLabelGate (A : I → Euc r → ℝ) (i j : I) : Euc r → ℝ :=
  if j=i then A j else fun _ => 0

def wrappedSingleLabelCorrection (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v t : ℝ)
    (q : Euc (r+m)) (i : I) : Euc (r+m) :=
  gradient (fun q' => log (wrappedPhysicalFieldRatio c (wrappedSingleLabelGate A i)
      n U ell v t q')) q

theorem wrapped_single_label_actual_correction (c : I → Euc r) (A : I → Euc r → ℝ)
    (hA : ∀ j, Measurable (A j)) (hB : ∀ j y, A j y ∈ Icc 0 1)
    (n : I → ℕ) (hn : ∀ j, 0<n j) (U : (j : I) → Fin (n j) → Fin m → ℝ)
    {ell v t : ℝ} (hL : 0<ell) (hv : 0<v) (ht : 0<t) (q : Euc (r+m)) (i : I) :
    let cloud := fun j => periodicPayload (wrappedPhaseCloud (U j)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    let prior := wrappedGatedAmbientPrior c (wrappedSingleLabelGate A i) cloud base
    let pubRef := wrappedGatedAmbientPrior c (fun _ _ => 0) cloud base
    wrappedSingleLabelCorrection c A n U ell v t q i =
      exactScore prior t q-exactScore pubRef t q := by
  intro cloud base prior pubRef
  symm
  apply wrapped_actual_ambient_score_correction c (wrappedSingleLabelGate A i) _ _ n hn U hL hv ht
  · intro j
    by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hA,measurable_const]
  · intro j y
    by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hB]

/-- The manuscript's public baseline plus masked clipped private corrections.
Only `seen` changes in the public comparison run. -/
def wrappedClippedOracle (b : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v T eps : ℝ)
    (seen : Finset I) (t : ℝ) (q : Euc (r+m)) : Euc (r+m) :=
  b t q + wrappedTimeGate T t •
    ∑ i ∈ seen, wrappedResponsibilityGate (wrappedPublicLabelPosterior c
      (physicalBlockSplit r m q).1 t i) • wrappedScoreClip t eps
        (wrappedSingleLabelCorrection c A n U ell v t q i)

omit [Nonempty I] in
theorem wrapped_clipped_oracle_eq_public_outside_time
    (b : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v eps : ℝ)
    (seen : Finset I) {T t : ℝ} (hT : 0<T) (h : t≤1/2 ∨ 2*T≤t) (q : Euc (r+m)) :
    wrappedClippedOracle b c A n U ell v T eps seen t q=b t q := by
  simp only [wrappedClippedOracle,wrappedTimeGate_zero hT h,zero_smul,add_zero]

omit [Nonempty I] in
theorem wrapped_clipped_oracle_diff_only_selected_unseen
    (b : Field (r+m)) (c : I → Euc r) (A : I → Euc r → ℝ)
    (n : I → ℕ) (U : (i : I) → Fin (n i) → Fin m → ℝ) (ell v T : ℝ) (seen : Finset I)
    {t eps : ℝ} (ht : 0<t) (he : 0<eps) (q : Euc (r+m))
    (h : wrappedClippedOracle b c A n U ell v T eps Finset.univ t q ≠
         wrappedClippedOracle b c A n U ell v T eps seen t q) :
    ∃ i ∉ seen, 2/3<wrappedPublicLabelPosterior c
        (physicalBlockSplit r m q).1 t i ∧
      eps/4 < sqrt t*‖wrappedSingleLabelCorrection c A n U ell v t q i‖ := by
  by_contra! H
  apply h
  unfold wrappedClippedOracle
  congr 2
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_cases hi' : wrappedPublicLabelPosterior c (physicalBlockSplit r m q).1 t i≤2/3
  · rw [wrappedResponsibilityGate_zero hi',zero_smul]
  · rw [wrappedScoreClip_zero ht he _ (H i hi (lt_of_not_ge hi')),smul_zero]

end
end DiffusionLower.Revision20261203
