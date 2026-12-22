import DiffusionLower.Revision20261203.PreprocessingWrappedFullVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedRecognition

/-! Blind recognition for the actual wrapped phase ensemble. The
positive Gaussian periodization itself bounds the probability of a
periodic ball; one does not need a volume approximation for the torus. -/

open MeasureTheory ProbabilityTheory Real Set Metric
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000
variable {m n : ℕ}

def wrappedBlindOneWord (ell R : ℝ) (x : Euc m) : Set (Fin m → ℝ) :=
  {u | ∃ h : Fin m → ℤ, ‖(WithLp.toLp 2 u : Euc m)+latticeShift ell h-x‖≤R}

theorem wrappedBlindOneWord_measurable (ell R : ℝ) (x : Euc m) :
    MeasurableSet (wrappedBlindOneWord ell R x) := by
  have H : wrappedBlindOneWord ell R x = ⋃ h : Fin m → ℤ,
      {u : Fin m → ℝ | ‖(WithLp.toLp 2 u : Euc m)+latticeShift ell h-x‖≤R} := by
    ext u
    simp only [wrappedBlindOneWord,mem_ofPred_eq,mem_iUnion]
  rw [H]
  apply MeasurableSet.iUnion
  intro h
  exact measurableSet_le
    ((((PiLp.continuous_toLp 2 _).measurable.add measurable_const).sub measurable_const).norm)
    measurable_const

theorem wrapped_blind_one_word_bound {ell R : ℝ} (hl : 0<ell) (hR : 0≤R)
    {s : ℝ≥0} (hs : 0<s) (x : Euc m) :
    let C := ell^m * ((2*π*(s:ℝ))^(-(m:ℝ)/2)*exp (-R^2/(2*(s:ℝ))))
    (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedBlindOneWord ell R x) ≤
      (ENNReal.ofReal C)⁻¹ := by
  intro C
  let P := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let W := wrappedWordENN ell s x
  let E := wrappedBlindOneWord ell R x
  have hC : 0<C := by unfold C; positivity
  have hMean : (∫⁻ u, W u ∂P)=1 := by
    unfold W wrappedWordENN P
    simp_rw [sub_eq_add_neg]
    exact normalized_torus_wrapped_product_mean hl hs.ne' (fun i => -x i)
  have hPoint (u : Fin m → ℝ) (hu : u∈E) : ENNReal.ofReal C≤W u := by
    obtain ⟨h,hh⟩ := hu
    have hL : C ≤ ell^m*gaussianKernel m (s:ℝ) ((WithLp.toLp 2 u : Euc m)+latticeShift ell h-x) := by
      unfold C gaussianKernel
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl.le _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.2
      have H := (sq_le_sq₀ (norm_nonneg _) hR).2 hh
      exact div_le_div_of_nonneg_right (neg_le_neg H) (by positivity)
    unfold W wrappedWordENN
    have hW := raw_wrapped_word_is_torus_product hs hl.le (WithLp.toLp 2 u : Euc m) x
    rw [ENNReal.tsum_mul_left] at hW
    change (ENNReal.ofReal (ell^m) *
        ∑' h : Fin m → ℤ, ENNReal.ofReal
          (gaussianKernel m (s:ℝ) ((WithLp.toLp 2 u : Euc m)+latticeShift ell h-x))) =
      (∏ i, periodicOneDimWeight ell (gaussianPDF (0:ℝ) s) (u i-x i)) at hW
    rw [← hW]
    exact (ENNReal.ofReal_le_ofReal hL).trans (by
      rw [ENNReal.ofReal_mul (pow_nonneg hl.le _)]
      exact mul_le_mul' le_rfl (ENNReal.le_tsum (f:=fun k : Fin m → ℤ => ENNReal.ofReal (gaussianKernel m (s:ℝ) ((WithLp.toLp 2 u : Euc m)+latticeShift ell k-x))) h))
  have hI : (∫⁻ u, E.indicator (fun _ => ENNReal.ofReal C) u ∂P) ≤ 1 := by
    rw [← hMean]
    apply lintegral_mono
    intro u
    by_cases H : u∈E
    · rw [indicator_of_mem H]
      exact hPoint u H
    · rw [indicator_of_notMem H]
      exact zero_le
  rw [lintegral_indicator_const (wrappedBlindOneWord_measurable ell R x)] at hI
  have H := mul_le_mul' (le_rfl : (ENNReal.ofReal C)⁻¹ ≤ _) hI
  rwa [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hC).ne'
    ENNReal.ofReal_ne_top,one_mul,mul_one] at H

theorem wrapped_blind_recognition_retained_bound {ell R : ℝ} (hl : 0<ell) (hR : 0≤R)
    {s : ℝ≥0} (hs : 0<s) (x : Euc m)
    (E : Set (Fin n → Fin m → ℝ)) (_hE : MeasurableSet E)
    (hMass : (1/2:ℝ≥0∞)≤(iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n) E) :
    let C := ell^m * ((2*π*(s:ℝ))^(-(m:ℝ)/2)*exp (-R^2/(2*(s:ℝ))))
    (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n) E)
      {U | x∈periodicPayloadRecognition (wrappedPhaseCloud U) ell R} ≤
      2*(n:ℝ≥0∞)*(ENNReal.ofReal C)⁻¹ := by
  intro C
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let P := iidLaw mu n
  let A := fun i : Fin n => (fun U : Fin n → Fin m → ℝ => U i) ⁻¹' wrappedBlindOneWord ell R x
  have hS : {U | x∈periodicPayloadRecognition (wrappedPhaseCloud U) ell R} = ⋃ i, A i := by
    ext U
    simp only [mem_ofPred_eq,periodicPayloadRecognition,mem_iUnion,A,mem_preimage,wrappedBlindOneWord]
    constructor
    · rintro ⟨⟨i,h⟩,hQ⟩
      exact ⟨i,h,by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev,wrappedPhaseCloud] using hQ⟩
    · rintro ⟨i,h,hQ⟩
      exact ⟨⟨i,h⟩,by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev,wrappedPhaseCloud] using hQ⟩
  rw [hS]
  refine (retainedBookLaw_charges_at_most_two P E hMass _).trans ?_
  have hI (i : Fin n) : P (A i)≤(ENNReal.ofReal C)⁻¹ := by
    change Measure.pi (fun _ : Fin n => mu) (Function.eval i ⁻¹' wrappedBlindOneWord ell R x)≤_
    rw [← Measure.map_apply (measurable_pi_apply i) (wrappedBlindOneWord_measurable ell R x),
      (measurePreserving_eval (fun _ : Fin n => mu) i).map_eq]
    exact wrapped_blind_one_word_bound hl hR hs x
  calc
    _ ≤ 2*(∑' i, P (A i)) := mul_le_mul' le_rfl (measure_iUnion_le A)
    _ ≤ 2*(∑' _i : Fin n, (ENNReal.ofReal C)⁻¹) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hI)
    _ = _ := by rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end
end DiffusionLower.Revision20261203
