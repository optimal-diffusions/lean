import SqrtDiffusion.Algorithm.Execution.CoarseJointCount

/-! # Jointly good actual observations supply the scalar and stored mixed-time decisions -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : EuclideanSpace ℝ ι) (δ L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)

theorem prefixJointPair_finish (m : E) (r0 r1 : Tests.ExactMomentRun (ι := ι) J) :
    coarsePrefixJointObservations s h δ z (finishCoarsePrefix z m (Real.exp (3*h)) L ell r0 r1) =
      prefixJointPair s h δ z m r0 r1 := by
  unfold finishCoarsePrefix
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem coarsePrefix_jointGood_original
    (hg : observedJointCount prior z (coarsePrefixJointObservations s h δ z
      (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell J g0 g1)).1) = 0) :
    g0 ∉ Tests.exactMomentJointBad prior s 1 z z δ J ∧
      ((prefixBaseline (exactVarianceScore prior) s z δ J g0).momentStatistic ≤ L →
        g1 ∉ Tests.exactMomentJointBad prior s (Real.exp (3*h)) z
          (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ J) := by
  rw [observedJointCount_eq_zero_iff, run_coarsePrefixProgram] at hg
  by_cases hb : (prefixBaseline (exactVarianceScore prior) s z δ J g0).momentStatistic ≤ L
  · simp only [hb, ite_true] at hg
    rw [prefixJointPair_finish] at hg
    have h0 := hg (momentObservation s 1 δ z (prefixBaseline (exactVarianceScore prior) s z δ J g0))
      (by simp [prefixJointPair])
    have h1 := hg (momentObservation s (Real.exp (3*h)) δ
      (Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) (s+3*h))
      (prefixLookahead (exactVarianceScore prior) s h z δ J g1)) (by
        simp [prefixJointPair, normalizedField_exactVarianceScore])
    refine ⟨?_, fun _ => ?_⟩
    · exact fun hbad => h0 ((prefixBaseline_jointBad prior s δ z g0).mpr hbad)
    · exact fun hbad => h1 ((prefixLookahead_jointBad prior s h δ z g1).mpr hbad)
  · simp only [hb, ite_false, coarsePrefixJointObservations] at hg
    have h0 := hg _ (List.mem_cons_self)
    exact ⟨fun hbad => h0 ((prefixBaseline_jointBad prior s δ z g0).mpr hbad), fun h => (hb h).elim⟩

theorem coarsePrefix_jointGood_noFalse (hh : 0 ≤ h) (hupper : 3*h ≤ Real.log 2)
    (hd : 0 < δ) (hdL : δ ≤ L) (hell : 0 < ell) (hmargin : 220*h*L ≤ ell/2)
    (hg : observedJointCount prior z (coarsePrefixJointObservations s h δ z
      (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell J g0 g1)).1) = 0) :
    ¬FalseReached L ell (prefixF0 prior s z) (prefixF1 prior s h z)
      (Tests.exactMixedTimeJeffreys prior s z (Real.exp (3*h)))
      (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell J g0 g1)).1 := by
  obtain ⟨hg0,hg1⟩ := coarsePrefix_jointGood_original prior s h z δ L ell g0 g1 hg
  obtain ⟨h0,h1,hM⟩ := prefix_flags (exactVarianceScore prior) s h z δ L ell J g0 g1
  simp only [prefixBaseline_exact, prefixLookahead_exact] at h0 h1 hM hg1
  have hs0 := Tests.exactMixedTimeBaselineRun_statistics prior s z δ J g0
  have hd0 := Tests.exactMoment_soundness_completeness_of_not_bad prior s 1 z z δ L hd hdL J g0 hg0
  rw [← hs0.1] at hd0
  have hd1 (hb : (Tests.exactMixedTimeBaselineRun prior s z δ J g0).momentStatistic ≤ L) :=
    Tests.exactMoment_soundness_completeness_of_not_bad prior s (Real.exp (3*h)) z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ L hd hdL J g1 (hg1 hb)
  have he : prefixMixed (exactVarianceScore prior) s h z δ J g0 g1 =
      Tests.exactMixedTimeStoredStatistic prior s z (Real.exp (3*h)) δ J (g0,g1) := by
    simp only [prefixMixed, prefixBaseline_exact, prefixLookahead_exact, Tests.exactMixedTimeStoredStatistic]
  rw [he] at hM
  intro hf
  rcases hf with (ha | ha) | ⟨hb,ha | ha⟩ | ⟨hb,ha | ha⟩
  · exact not_lt_of_ge (hd0.1 (h0.mp ha.1)) ha.2
  · have ht := h0.mpr (hd0.2 ha.2)
    simp_all
  · exact not_lt_of_ge ((hd1 (h0.mp hb)).1 (h1.mp ha.1).2) ha.2
  · have ht := h1.mpr ⟨h0.mp hb, (hd1 (h0.mp hb)).2 ha.2⟩
    simp_all
  · have hdM := Tests.exactMixedTimeStored_decisions_of_joint_good prior s z h δ L ell
      hh hupper hd hdL hell hmargin J g0 g1 hg0 (hg1 (h1.mp hb).1) (h1.mp hb).1 (h1.mp hb).2
    exact not_lt_of_ge (hdM.1 (hM.mp ha.1).2.2) ha.2
  · have hdM := Tests.exactMixedTimeStored_decisions_of_joint_good prior s z h δ L ell
      hh hupper hd hdL hell hmargin J g0 g1 hg0 (hg1 (h1.mp hb).1) (h1.mp hb).1 (h1.mp hb).2
    have ht := hM.mpr ⟨(h1.mp hb).1, (h1.mp hb).2, hdM.2 ha.2⟩
    simp_all

theorem coarsePrefix_jointGood_mixedError (hh : 0 ≤ h) (hupper : 3*h ≤ Real.log 2)
    (hd : 0 < δ) (hdL : δ ≤ L)
    (hg : observedJointCount prior z (coarsePrefixJointObservations s h δ z
      (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell J g0 g1)).1) = 0)
    (hp : (run (exactVarianceScore prior) (coarsePrefixProgram s h z δ L ell J g0 g1)).1.lookaheadPassed = true) :
    |prefixMixed (exactVarianceScore prior) s h z δ J g0 g1 -
      Tests.exactMixedTimeJeffreys prior s z (Real.exp (3*h))| ≤ 220*h*L := by
  obtain ⟨hg0,hg1⟩ := coarsePrefix_jointGood_original prior s h z δ L ell g0 g1 hg
  obtain ⟨hS0,hS1⟩ := (prefix_flags (exactVarianceScore prior) s h z δ L ell J g0 g1).2.1.mp hp
  have hg1' := hg1 hS0
  simp only [prefixBaseline_exact, prefixLookahead_exact] at hS0 hS1
  have hs0 := Tests.exactMixedTimeBaselineRun_statistics prior s z δ J g0
  have hF0 := (Tests.exactMoment_soundness_completeness_of_not_bad prior s 1 z z δ L hd hdL J g0 hg0).1
    (hs0.1 ▸ hS0)
  have hF1 := (Tests.exactMoment_soundness_completeness_of_not_bad prior s (Real.exp (3*h)) z
    (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ L hd hdL J g1 hg1').1 hS1
  have ht0 := (Tests.exactMoment_joint_accuracy_of_not_bad prior s 1 z z δ J g0 hg0).2.2
  have ht1 := (Tests.exactMoment_joint_accuracy_of_not_bad prior s (Real.exp (3*h)) z
    (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))) δ J g1 hg1').2.2
  change |(Tests.exactMixedTimeLookaheadRun prior s z (Real.exp (3*h)) δ J g1).traceEstimate -
    Matrix.trace (Tests.testedSecondMomentMatrix prior s (Real.exp (3*h)) z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3*h))))| ≤ _ at ht1
  rw [← hs0.2] at ht0
  have herr := Tests.exactMixedTimeTraceStatistic_error_source prior s z h L δ
    (Tests.exactMixedTimeBaselineRun prior s z δ J g0).traceEstimate
    (Tests.exactMixedTimeLookaheadRun prior s z (Real.exp (3*h)) δ J g1).traceEstimate
    hh hupper (by linarith) hd.le hdL (by linarith) (by linarith)
  rw [← Tests.runExactMixedTimeStored_actual prior s z (Real.exp (3*h)) δ J g0 g1] at herr
  simpa only [prefixMixed, prefixBaseline_exact, prefixLookahead_exact] using herr

omit ell g0 g1 in
theorem coarseAuxFalse_jointBad (hd : 0 < δ) (hdL : δ ≤ L) (r : CoarseAuxRecord J ι)
    (hf : CoarseAuxFalse prior s h z L r) :
    ObservedMomentJointBad prior z (coarseAuxJointObservation s h δ r) := by
  by_contra hg
  obtain ⟨hlo,hhi,_⟩ := observedMoment_joint_accuracy prior z _ hg
  change coarseAuxFrobenius prior s h z r.2.1 / 2 - δ/200 ≤ r.2.2.2.momentStatistic at hlo
  change r.2.2.2.momentStatistic ≤ 2*coarseAuxFrobenius prior s h z r.2.1 + δ/200 at hhi
  rcases hf with ⟨hS,hF⟩ | ⟨hS,hF⟩ <;> linarith

end SqrtDiffusion.Algorithm.Execution
