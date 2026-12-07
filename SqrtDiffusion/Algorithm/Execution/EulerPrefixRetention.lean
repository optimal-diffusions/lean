import SqrtDiffusion.Algorithm.Execution.EulerPrefixRecord

/-! # Earlier-only retention of actual baseline data

The retained event includes reaching, the genuine start moment, baseline joint
accuracy and baseline acceptance. It imposes nothing on the later tests. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem testedBaseline_eq_cov (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Tests.testedSecondMomentMatrix prior s 1 z z = Posterior.channelCovMat prior s z := by
  funext i j
  change (1 : ℝ)⁻¹ ^ 2 * Posterior.channelCovarianceMatrix prior (s + Real.log 1) z i j +
    ((1 : ℝ)⁻¹ • Channel.posteriorMean prior (s + Real.log 1) z - Channel.posteriorMean prior s z) i *
    ((1 : ℝ)⁻¹ • Channel.posteriorMean prior (s + Real.log 1) z - Channel.posteriorMean prior s z) j = _
  simp
  rfl

theorem baselineJointGood_covariance (s eps L : ℝ) (z : EuclideanSpace ℝ ι)
    (r0 : Tests.ExactMomentRun (ι := ι) J) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hg : ¬ ObservedMomentJointBad prior z (momentObservation s 1 eps z r0))
    (ha : r0.momentStatistic ≤ L) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ 3 * L := by
  have hb := (observedMoment_joint_accuracy prior z (momentObservation s 1 eps z r0) hg).1
  simp only [observedMomentFrobenius, momentObservation, testedBaseline_eq_cov] at hb
  linarith

variable {H : Type*} [MeasurableSpace H]

/-- All conditions precede the new look-ahead test. Later rejection is retained. -/
def eulerPrefixRecordKeep (s eps D : ℝ) (z : H → EuclideanSpace ℝ ι) (A : Set H) :
    Set (EulerPrefixRecord H J ι) :=
  {r | r.1 ∈ A ∧ Posterior.PosteriorExpMoment prior s (z r.1) (1 / 32) D ∧
    ¬ ObservedMomentJointBad prior (z r.1)
      (momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1)) ∧ r.2.1.startPassed = true}

theorem measurableSet_eulerPrefixRecordKeep (s eps D : ℝ) (z : H → EuclideanSpace ℝ ι)
    (A : Set H) (hz : Measurable z) (hA : MeasurableSet A) :
    MeasurableSet (eulerPrefixRecordKeep (J := J) prior s eps D z A) := by
  have hx : Measurable (fun r : EulerPrefixRecord H J ι => z r.1) := hz.comp measurable_fst
  have hb : Measurable (fun r : EulerPrefixRecord H J ι => prefixBaselineData r.2.1) :=
    measurable_prefixBaselineData.comp measurable_snd.fst
  have ho : Measurable (fun r : EulerPrefixRecord H J ι =>
      momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (hx.prodMk hb)))
  have hbad : MeasurableSet {r : EulerPrefixRecord H J ι |
      ObservedMomentJointBad prior (z r.1)
        (momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1))} :=
    ((measurable_observedMomentJointBad prior).comp (hx.prodMk ho)).setOf
  have hm : MeasurableSet {r : EulerPrefixRecord H J ι |
      Posterior.PosteriorExpMoment prior s (z r.1) (1 / 32) D} := by
    simp_rw [posteriorExpMoment_iff_conditional_le]
    have hi : Measurable (fun r : EulerPrefixRecord H J ι => (s, z r.1)) :=
      measurable_const.prodMk hx
    have hmoment : Measurable (fun r : EulerPrefixRecord H J ι =>
        Channel.posteriorThetaExponentialMoment prior s (z r.1)) := by
      simpa only [Function.comp_def] using
        (Channel.measurable_posteriorThetaExponentialMoment prior).comp hi
    exact measurableSet_le hmoment measurable_const
  have hp : MeasurableSet {r : EulerPrefixRecord H J ι | r.2.1.startPassed = true} :=
    (measurableSet_singleton true).preimage (measurable_startPassed.comp measurable_snd.fst)
  exact (measurable_fst hA).inter (hm.inter (hbad.compl.inter hp))

/-- Literal pullback of the keep event under the complete actual record map. -/
def eulerPrefixRetained (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H) : Set H :=
  eulerPrefixRecord prior s h eps L ell z g0 g1 ⁻¹' eulerPrefixRecordKeep prior s eps D z A

theorem measurableSet_eulerPrefixRetained (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hA : MeasurableSet A) :
    MeasurableSet (eulerPrefixRetained prior s h eps D L ell z g0 g1 A) :=
  (measurable_eulerPrefixRecord prior s h eps L ell z g0 g1 hz h0 h1)
    (measurableSet_eulerPrefixRecordKeep prior s eps D z A hz hA)

omit [MeasurableSpace H] in
theorem mem_eulerPrefixRetained (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H) (w : H) :
    w ∈ eulerPrefixRetained prior s h eps D L ell z g0 g1 A ↔
      w ∈ A ∧ Posterior.PosteriorExpMoment prior s (z w) (1 / 32) D ∧
      ¬ ObservedMomentJointBad prior (z w)
        (momentObservation s 1 eps (z w) (prefixBaseline (exactVarianceScore prior) s (z w) eps J (g0 w))) ∧
      (prefixBaseline (exactVarianceScore prior) s (z w) eps J (g0 w)).momentStatistic ≤ L := by
  simp only [eulerPrefixRetained, Set.mem_preimage, eulerPrefixRecordKeep, Set.mem_ofPred_eq,
    eulerPrefixRecord, run_coarsePrefix_baseline, prefix_startPassed, decide_eq_true_eq]

omit [MeasurableSpace H] in
theorem eulerPrefixRetained_subset_reach (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H) :
    eulerPrefixRetained prior s h eps D L ell z g0 g1 A ⊆ A := by
  intro w hw
  exact ((mem_eulerPrefixRetained prior s h eps D L ell z g0 g1 A w).mp hw).1

omit [MeasurableSpace H] in
theorem eulerPrefixRetained_startGood (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H)
    (heps : 0 < eps) (hepsL : eps ≤ L) :
    eulerPrefixRetained prior s h eps D L ell z g0 g1 A ⊆ z ⁻¹' eulerStartGood prior s D L := by
  intro w hw
  obtain ⟨_,hm,hg,ha⟩ := (mem_eulerPrefixRetained prior s h eps D L ell z g0 g1 A w).mp hw
  exact ⟨hm, baselineJointGood_covariance prior s eps L (z w) _ heps hepsL hg ha⟩

omit [MeasurableSpace H] in
theorem eulerPrefixRetained_lookahead_reached (s h eps D L ell : ℝ) (z : H → EuclideanSpace ℝ ι)
    (g0 g1 : H → Fin J → EuclideanSpace ℝ ι) (A : Set H) {w : H}
    (hw : w ∈ eulerPrefixRetained prior s h eps D L ell z g0 g1 A) :
    (eulerPrefixRecord prior s h eps L ell z g0 g1 w).2.1.startPassed = true := hw.2.2.2

end SqrtDiffusion.Algorithm.Execution
