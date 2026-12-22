import DiffusionLower.Revision20261203.PreprocessingSineConditionalPayload

/-! The signed recognition test at a clean decoded label, on the same
literal noisy payload. A later comparison pays only the actual chance
that the label noise changes the orthant. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r : ℕ}

def sineSignedTest (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (δ : ℝ) (U : Finset (Orthant r)) (p : Euc r × ℝ) : ℝ :=
  if trueOrthant p.1∈U then orthantSign (sg (trueOrthant p.1)) *
    sin (freq (trueOrthant p.1)*p.2/(1+δ)) else 0

theorem sineSignedTest_abs_le_one (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (δ : ℝ) (U : Finset (Orthant r)) (p : Euc r × ℝ) : |sineSignedTest sg freq δ U p|≤1 := by
  classical
  by_cases h : trueOrthant p.1∈U
  · rw [sineSignedTest,ite_eq_left h,abs_mul,show |orthantSign (sg (trueOrthant p.1))|=1 by
      cases sg (trueOrthant p.1) <;> simp [orthantSign],one_mul]
    exact abs_sin_le_one _
  · simp [sineSignedTest,h]

theorem sineSignedTest_measurable (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (δ : ℝ) (U : Finset (Orthant r)) : Measurable (sineSignedTest sg freq δ U) := by
  classical
  have hEq : sineSignedTest sg freq δ U=fun p => ∑ j∈U,
      if trueOrthant p.1=j then orthantSign (sg j)*sin (freq j*p.2/(1+δ)) else 0 := by
    funext p
    by_cases h : trueOrthant p.1∈U
    · rw [Finset.sum_eq_single_of_mem _ h]
      · simp [sineSignedTest,h]
      · intro j _ hj
        simp [Ne.symm hj]
    · simp only [sineSignedTest,ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hh : trueOrthant p.1≠j := fun he => h (he.symm ▸ hj)
      simp [hh]
  rw [hEq]
  apply Finset.measurable_sum
  intro j _
  exact (show Measurable (fun p : Euc r × ℝ => orthantSign (sg j)*sin (freq j*p.2/(1+δ))) by
    unfold orthantSign
    fun_prop).ite ((measurableSet_trueOrthant_fiber j).preimage measurable_fst) measurable_const

theorem sine_unexposed_mean_mask_real (U : Finset (Orthant r)) {h : ℝ} (hh : 0<h) :
    (U.card:ℝ)*(1/2:ℝ)^r-4*(r:ℝ)*h ≤
      ∫ z, ∑ j∈U, orthantMask h j z ∂stdGaussian (Euc r) := by
  let G := stdGaussian (Euc r)
  let f := fun z : Euc r => ∑ j∈U, orthantMask h j z
  have hF0 (z : Euc r) : 0≤f z := Finset.sum_nonneg (fun j _ => orthantMask_nonneg h j z)
  have hF1 (z : Euc r) : f z≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun i _ _ =>
      orthantMask_nonneg h i z)).trans (orthantMask_sum_le_one hh z)
  have hFm : Measurable f := Finset.measurable_sum _ (fun j _ => orthantMask_measurable h j)
  have hI : Integrable f G :=
    (integrable_const (1:ℝ)).mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hF0 z)]
      exact hF1 z))
  have H := actual_clean_unexposed_active_mass U hh
  have he (z : Euc r) : (∑ j∈U, ENNReal.ofReal (orthantMask h j z))=ENNReal.ofReal (f z) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => orthantMask_nonneg h j z).symm
  simp_rw [he] at H
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hF0)] at H
  have hB : ENNReal.ofReal ((U.card:ℝ)*(1/2:ℝ)^r)=(U.card:ℝ≥0∞)*(1/2:ℝ≥0∞)^r := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    simp
  rw [← hB,← ENNReal.ofReal_sub _ (by positivity : 0≤4*(r:ℝ)*h)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hF0)).1 H

theorem sineSignedTest_clean_literal_expectation_lower {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (U : Finset (Orthant r))
    (δ : ℝ≥0) (hδ : (δ:ℝ)≤1)
    (hFreq : ∀ j, 3≤freq j ∧ (δ:ℝ)*(freq j)^2≤1/100) :
    (1/5:ℝ)*((U.card:ℝ)*(1/2:ℝ)^r-4*(r:ℝ)*h)≤
      ∫ p, (∫ g, sineSignedTest sg freq δ U (p.1,p.2+g) ∂gaussianReal 0 δ) ∂orthantSinePrior h sg freq := by
  classical
  let Q := gaussianReal 0 δ
  let G := stdGaussian (Euc r)
  let F := fun p : Euc r × ℝ => ∫ g, sineSignedTest sg freq δ U (p.1,p.2+g) ∂Q
  let D := fun z : Euc r => ∑ j∈U, orthantMask h j z
  have hJ : Measurable (fun q : (Euc r × ℝ) × ℝ =>
      sineSignedTest sg freq δ U (q.1.1,q.1.2+q.2)) :=
    (sineSignedTest_measurable sg freq δ U).comp (by fun_prop)
  have hF : Measurable F := (hJ.stronglyMeasurable.integral_prod_right').measurable
  have hF1 (p : Euc r × ℝ) : |F p|≤1 := by
    unfold F
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hPoint : ∀ᵐ g : ℝ ∂Q, ‖sineSignedTest sg freq δ U (p.1,p.2+g)‖≤(1:ℝ) :=
      Filter.Eventually.of_forall (fun g => by
        rw [Real.norm_eq_abs]
        exact sineSignedTest_abs_le_one sg freq δ U (p.1,p.2+g))
    exact (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (integrable_const (1:ℝ)) hPoint).trans_eq
      (by simp)
  have hFactor := orthantSine_actual_conditional_payload hh sg freq F hF hF1
  let f := fun p : Euc r × ℝ => orthantSineRatio h sg freq p.1 p.2
  let A := fun z : Euc r => ∫ x, F (z,x) ∂sineTiltedGaussian (freq (trueOrthant z))
      (orthantMask h (trueOrthant z) z/2) (orthantSign (sg (trueOrthant z)))
  have hA : Integrable A G := by
    let P := gaussianReal 0 1
    have hf : Measurable f := orthantSineRatio_measurable _ _ _
    have hInt : Integrable (fun p => f p*F p) (G.prod P) := by
      apply Integrable.mono' (integrable_const (3/2:ℝ)) (hf.mul hF).aestronglyMeasurable
      filter_upwards [] with p
      change |f p*F p|≤_
      have hB := orthantSineRatio_interval hh sg freq p.1 p.2
      rw [abs_mul,abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hB.1)]
      exact (mul_le_mul_of_nonneg_left (hF1 p) ((by norm_num : (0:ℝ)≤1/2).trans hB.1)).trans
        (by simpa only [mul_one] using hB.2)
    apply hInt.integral_prod_left.congr
    filter_upwards [] with z
    have hf' : Measurable (fun x => ENNReal.ofReal (f (z,x))) :=
      hf.ennreal_ofReal.comp measurable_prodMk_left
    unfold A sineTiltedGaussian
    simp_rw [← orthantSineRatio_selected hh sg freq z]
    rw [integral_withDensity_eq_integral_toReal_smul hf'
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [] with x
    change f (z,x)*F (z,x)=(ENNReal.ofReal (f (z,x))).toReal • F (z,x)
    have hPos : 0≤f (z,x) := (by norm_num : (0:ℝ)≤1/2).trans
      (orthantSineRatio_interval hh sg freq z x).1
    rw [ENNReal.toReal_ofReal hPos,smul_eq_mul]
  change _≤∫ p, F p ∂orthantSinePrior _ _ _
  rw [hFactor]
  apply ((mul_le_mul_of_nonneg_left (sine_unexposed_mean_mask_real U hh)
    (by norm_num : (0:ℝ)≤1/5)).trans_eq (integral_const_mul (1/5:ℝ) D).symm).trans
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (by norm_num) 
      (Finset.sum_nonneg (fun j _ => orthantMask_nonneg _ j z)))) hA
  filter_upwards [] with z
  change (1/5:ℝ)*D z≤A z
  let j := trueOrthant z
  by_cases H : j∈U
  · have hD : D z=orthantMask h j z := by
      unfold D
      rw [Finset.sum_eq_single_of_mem _ H]
      intro i _ hi
      exact orthantMask_eq_zero_of_other hh z hi
    have hSig : |orthantSign (sg j)|=1 := by cases sg j <;> simp [orthantSign]
    have hv := signed_payload_after_literal_noise_constant (hFreq j).1
      (div_nonneg (orthantMask_nonneg _ j z) (by norm_num))
      (by linarith [orthantMask_le_one h j z] : orthantMask h j z/2≤1)
      hSig δ hδ (hFreq j).2
    rw [hD]
    have HH (x : ℝ) : F (z,x)=∫ g, orthantSign (sg j)*sin (freq j*(x+g)/(1+(δ:ℝ))) ∂Q := by
      simp [F,sineSignedTest,show trueOrthant z∈U from H,j]
    unfold A
    simp_rw [HH]
    exact (show _=_ by ring).trans_le hv
  · have hD : D z=0 := by
      unfold D
      exact Finset.sum_eq_zero (fun i hi => orthantMask_eq_zero_of_other hh z
        (fun he => H (show trueOrthant z∈U from he ▸ hi)))
    have hF0 (x : ℝ) : F (z,x)=0 := by
      simp [F,sineSignedTest,show trueOrthant z∉U from H]
    rw [hD]
    unfold A
    simp_rw [hF0,integral_zero,mul_zero,le_refl]

end
end DiffusionLower.Revision20261203
