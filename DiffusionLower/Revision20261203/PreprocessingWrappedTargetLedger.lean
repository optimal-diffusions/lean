import DiffusionLower.Revision20261203.PreprocessingWrappedTargetRecognition
import DiffusionLower.Revision20261203.PreprocessingWrappedCompetition

/-! The true terminal event mass is proportional to the *unexposed*
label fraction. This is an actual physical score lower-bound test. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Metric Real
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2700000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_gated_target_unseen_recognition_mass (c : I → Euc r)
    (A : I → Euc r → ℝ) (hA : ∀ i, Measurable (A i)) (hB : ∀ i y, A i y∈Icc 0 1)
    (n : I → ℕ) (hn : ∀ i, 0<n i) (words : (i : I) → Fin (n i) → Fin m → ℝ)
    {ell v R : ℝ} (hL : 0<ell) (hv : 0<v) (J : Finset I) {p q : ℝ≥0∞}
    (hLmass : ∀ i∈J, p ≤ smoothed
      ((physicalShiftGaussian 1 (c i)).withDensity (fun y => ENNReal.ofReal (A i y/2))) 1
       {z | isolatedLabel c z i})
    (hQ : q ≤ stdGaussian (Euc m) (closedBall 0 R)) :
    let cloud := fun i => periodicPayload (wrappedPhaseCloud (words i)) ell v
    let base := physicalShiftGaussian v (0:Euc m)
    ((Fintype.card I:ℝ≥0∞)⁻¹ * J.card)*(p*q)≤
      smoothed (wrappedGatedAmbientPrior c A cloud base) 1
        (wrappedUnseenPeriodicTest c n words ell R J) := by
  intro cloud base
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  let _ (i : I) : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hL hv (hn i) (words i)
  let e := physicalBlockSplit r m
  let label := fun i => {z | isolatedLabel c z i}
  let payload := fun i => periodicPayloadRecognition (wrappedPhaseCloud (words i)) ell R
  let E := labeledFreshRecognition label payload J
  have hE : MeasurableSet E := by
    unfold E labeledFreshRecognition
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
      (measurableSet_isolatedLabel c i).prod (measurable_periodicPayloadRecognition _ _ _)))
  have hMix := wrapped_true_observation_mixture TrainingKind.endpoint 1 c A hA hB cloud
    (fun _ => inferInstance) base
  change smoothed (wrappedGatedAmbientPrior c A cloud base) 1 =
    ∑ i, (Fintype.card I:ℝ≥0∞)⁻¹ • smoothed
      ((wrappedGatedLabelPayload (c i) (A i) (cloud i) base).map e.symm) 1 at hMix
  change _ ≤ smoothed (wrappedGatedAmbientPrior c A cloud base) 1 (e ⁻¹' E)
  rw [hMix,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  let w : ℝ≥0∞ := (Fintype.card I:ℝ≥0∞)⁻¹
  change w*(J.card:ℝ≥0∞)*(p*q)≤_
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun _ _ _ => zero_le))
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul' le_rfl
  rw [← Measure.map_apply e.continuous.measurable hE,
    wrapped_split_gated_smoothed_source (c i) (A i) (hA i) (hB i) (cloud i) base (by norm_num)]
  let a := (physicalShiftGaussian 1 (c i)).withDensity (fun y => ENNReal.ofReal (A i y/2))
  let b := (physicalShiftGaussian 1 (c i)).withDensity (fun y => ENNReal.ofReal (1-A i y/2))
  let _ : IsProbabilityMeasure (smoothed (cloud i) 1) := isProbabilityMeasure_smoothed _ _
  have hSub : label i ×ˢ payload i ⊆ E := fun y hy => mem_iUnion₂.2 ⟨i,hi,hy⟩
  have hC : q ≤ smoothed (cloud i) 1 (payload i) := by
    let s := Real.toNNReal v
    have hS : (s:ℝ)=v := Real.coe_toNNReal _ hv.le
    have hs : 0<s := Real.toNNReal_pos.2 hv
    have hF : empiricalWrappedKernel (wrappedPhaseCloud (words i)) ell v 0≠∞ := by
      rw [← hS]
      exact empirical_wrapped_ne_top hL hs (hn i) _
    have hPos := wrapped_empirical_real_pos hL hv (hn i) 0 (words i)
    have hNZ : empiricalWrappedKernel (wrappedPhaseCloud (words i)) ell v 0≠0 := by
      intro H
      simp [empiricalWrappedReal,H] at hPos
    exact hQ.trans (periodicPayload_true_recognition _ ell v R hNZ hF)
  calc
    _ ≤ (smoothed a 1).prod (smoothed (cloud i) 1) (label i ×ˢ payload i) := by
      rw [Measure.prod_prod]
      exact mul_le_mul' (hLmass i hi) hC
    _ ≤ (smoothed a 1).prod (smoothed (cloud i) 1) E := measure_mono hSub
    _ ≤ _ := by
      change ((smoothed a 1).prod (smoothed (cloud i) 1)) E ≤
        ((smoothed a 1).prod (smoothed (cloud i) 1)+(smoothed b 1).prod (smoothed base 1)) E
      rw [Measure.add_apply]
      exact le_self_add

end
end DiffusionLower.Revision20261203
