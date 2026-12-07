import SqrtDiffusion.Algorithm.Execution.CoarseJointSlots

/-! # Completed-array count and canonical original-slot majorant -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
open scoped Classical
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι
variable (hJ : 2 ≤ J) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h Cstar δ L ell : ℝ) (z : EuclideanSpace ℝ ι)

/-- Counterfactual indicator at one original auxiliary slot, never an executed-observation claim. -/
def coarseOriginalJointBad (gs : CoarseSeed J ι) (k : Fin J × Posterior.HullIndex J) : Prop :=
  gs.2 k ∈ Tests.exactMomentJointBad prior s (Real.exp (3*h)) z
    (coarsePotentialPoint hJ prior s h Cstar z k) δ J

def coarseOriginalJointCount (gs : CoarseSeed J ι) : ℕ :=
  (if gs.1.1 ∈ Tests.exactMomentJointBad prior s 1 z z δ J then 1 else 0) +
  (if gs.1.2 ∈ Tests.exactMomentJointBad prior s (Real.exp (3*h)) z
    (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ J then 1 else 0) +
  ∑ i : Fin J, ∑ l : Fin (2*J^2),
    if coarseOriginalJointBad hJ prior s h Cstar δ z gs (i, (coarseAuxOrdinal J).symm l) then 1 else 0

omit hJ h Cstar L ell in
theorem prefixBaseline_jointBad (g0 : Fin J → E) :
    ObservedMomentJointBad prior z (momentObservation s 1 δ z
      (prefixBaseline (exactVarianceScore prior) s z δ J g0)) ↔
      g0 ∈ Tests.exactMomentJointBad prior s 1 z z δ J := by
  rw [prefixBaseline_exact]
  have hs := Tests.exactMixedTimeBaselineRun_statistics prior s z δ J g0
  simp only [ObservedMomentJointBad, observedMomentFrobenius, observedMomentTrace, momentObservation,
    hs.1, hs.2, Tests.exactMomentJointBad, Set.mem_ofPred_eq]

omit hJ Cstar L ell in
theorem prefixLookahead_jointBad (g1 : Fin J → E) :
    ObservedMomentJointBad prior z (momentObservation s (Real.exp (3*h)) δ
      (Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) (s+3*h))
      (prefixLookahead (exactVarianceScore prior) s h z δ J g1)) ↔
      g1 ∈ Tests.exactMomentJointBad prior s (Real.exp (3*h)) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ J := by
  rw [prefixLookahead_exact]
  have he : Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) (s+3*h) =
      Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h)) := by
    simpa only [prefixEuler, normalizedField_exactVarianceScore] using prefixEuler_exact prior s h z
  rw [he]
  exact Iff.rfl

omit L ell in
theorem coarsePotentialJointObservation_exact (gs : CoarseSeed J ι) (i : Fin J) (l : Fin (2*J^2)) :
    coarseAuxJointObservation s h δ
      (coarseAuxPotentialRecord hJ s h Cstar z (Channel.posteriorMean prior s z) δ
        (coarseRoundValues hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior)
          (coarseStoredAdvance hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior) i.val none))
        (fun k => gs.2 (i,k)) (exactVarianceScore prior) ((coarseAuxOrdinal J).symm l)) =
    momentObservation s (Real.exp (3*h)) δ
      (coarsePotentialPoint hJ prior s h Cstar z (i, (coarseAuxOrdinal J).symm l))
      (Tests.exactMomentTestRun prior s (Real.exp (3*h)) z
        (coarsePotentialPoint hJ prior s h Cstar z (i, (coarseAuxOrdinal J).symm l)) δ J
        (gs.2 (i, (coarseAuxOrdinal J).symm l))) := by
  have ha : coarseStoredAdvance hJ s h z (Channel.posteriorMean prior s z)
      (exactVarianceScore prior) i.val none =
      coarseStoredRecurrence hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior) i.val := by
    simpa only [Nat.zero_add, coarseStoredRecurrence] using coarseStoredAdvance_recurrence hJ s h z
      (Channel.posteriorMean prior s z) (exactVarianceScore prior) i.val 0
  simp only [coarseAuxJointObservation, coarseAuxPotentialRecord, ha, coarsePotentialPoint,
    coarsePotentialValues, normalizedField_exactVarianceScore, Tests.exactMomentTestRun, Real.log_exp]

omit L ell in
theorem coarseOriginalJointSlots_count (gs : CoarseSeed J ι) :
    observedJointCount prior z (coarseOriginalJointSlots hJ s h Cstar z δ
      (exactVarianceScore prior) gs.1.1 gs.1.2 (fun i k => gs.2 (i,k))) =
      coarseOriginalJointCount hJ prior s h Cstar δ z gs := by
  rw [coarseOriginalJointSlots, observedJointCount_append]
  unfold prefixJointPair
  simp only [observedJointCount_cons, observedJointCount_nil, add_zero,
    normalizedField_exactVarianceScore, prefixBaseline_jointBad, prefixLookahead_jointBad]
  unfold coarsePotentialJointLoop
  rw [observedJointCount_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, coarsePotentialJointRound,
    observedJointCount_ofFn, coarsePotentialJointObservation_exact, observedMomentJointBad_actual]
  rfl

theorem coarseJoint_count_le_original (gs : CoarseSeed J ι) :
    observedJointCount prior z (coarseJointObservations s h δ z
      (run (exactVarianceScore prior) (coarsePrecorrectorProgram hJ s h Cstar z δ L ell
        gs.1.1 gs.1.2 (fun i k => gs.2 (i,k)))).1) ≤
      coarseOriginalJointCount hJ prior s h Cstar δ z gs := by
  rw [← coarseOriginalJointSlots_count]
  exact observedJointCount_sublist prior z
    (coarseJointObservations_sublist hJ s h Cstar z δ L (exactVarianceScore prior) ell _ _ _)

omit prior in
theorem coarseJointObservations_length_le (score : ℝ → E → E) (gs : CoarseSeed J ι) :
    (coarseJointObservations s h δ z
      (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell
        gs.1.1 gs.1.2 (fun i k => gs.2 (i,k)))).1).length ≤ 2+2*J^3 := by
  simpa only [coarseOriginalJointSlots_length] using
    (coarseJointObservations_sublist hJ s h Cstar z δ L score ell _ _ _).length_le

end SqrtDiffusion.Algorithm.Execution
