import SqrtDiffusion.Algorithm.Execution.DispatchFalseStopping

/-! # Joint norm/trace accuracy read from an actually stored moment run

This observation adds no field to the executed result. Its nominal parameters
are supplied by the source address and the already computed nominal point.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Starting time, relative scale, probe precision, nominal point and full actual moment data. -/
abbrev MomentObservation (J : ℕ) (ι : Type*) :=
  ℝ × ℝ × ℝ × EuclideanSpace ℝ ι × Tests.ExactMomentRun (ι := ι) J

variable {J : ℕ}
def momentObservation (s v δ : ℝ) (x : E) (m : Tests.ExactMomentRun (ι := ι) J) : MomentObservation J ι :=
  (s, v, δ, x, m)

def observedMomentFrobenius (prior : Measure E) [IsProbabilityMeasure prior] (z : E)
    (o : MomentObservation J ι) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior o.1 o.2.1 z o.2.2.2.1))

def observedMomentTrace (prior : Measure E) [IsProbabilityMeasure prior] (z : E)
    (o : MomentObservation J ι) : ℝ :=
  Matrix.trace (Tests.testedSecondMomentMatrix prior o.1 o.2.1 z o.2.2.2.1)

/-- Failure of either source norm bound or the source trace bound; an array is counted only once. -/
def ObservedMomentJointBad (prior : Measure E) [IsProbabilityMeasure prior] (z : E)
    (o : MomentObservation J ι) : Prop :=
  o.2.2.2.2.momentStatistic < observedMomentFrobenius prior z o / 2 - o.2.2.1 / 200 ∨
    2 * observedMomentFrobenius prior z o + o.2.2.1 / 200 < o.2.2.2.2.momentStatistic ∨
    4 * observedMomentFrobenius prior z o + o.2.2.1 / 200 <
      |o.2.2.2.2.traceEstimate - observedMomentTrace prior z o|

theorem observedMomentJointBad_actual (prior : Measure E) [IsProbabilityMeasure prior]
    (s v δ : ℝ) (z x : E) (gs : Fin J → E) :
    ObservedMomentJointBad prior z (momentObservation s v δ x (Tests.exactMomentTestRun prior s v z x δ J gs)) ↔
      gs ∈ Tests.exactMomentJointBad prior s v z x δ J := Iff.rfl

theorem observedMoment_joint_accuracy (prior : Measure E) [IsProbabilityMeasure prior]
    (z : E) (o : MomentObservation J ι) (h : ¬ ObservedMomentJointBad prior z o) :
    observedMomentFrobenius prior z o / 2 - o.2.2.1 / 200 ≤ o.2.2.2.2.momentStatistic ∧
    o.2.2.2.2.momentStatistic ≤ 2 * observedMomentFrobenius prior z o + o.2.2.1 / 200 ∧
    |o.2.2.2.2.traceEstimate - observedMomentTrace prior z o| ≤
      4 * observedMomentFrobenius prior z o + o.2.2.1 / 200 := by
  simpa only [ObservedMomentJointBad, not_or, not_lt] using h

theorem measurable_observedMomentJointBad (prior : Measure E) [IsProbabilityMeasure prior] :
    Measurable (fun q : E × MomentObservation J ι => ObservedMomentJointBad prior q.1 q.2) := by
  have hF : Measurable (fun q : E × MomentObservation J ι => observedMomentFrobenius prior q.1 q.2) := by
    unfold observedMomentFrobenius
    exact (Tests.measurable_historyTestedFrobeniusSq prior (fun q : E × MomentObservation J ι => q.2.1) (fun q : E × MomentObservation J ι => q.2.2.1)
      Prod.fst (fun q : E × MomentObservation J ι => q.2.2.2.2.1) measurable_snd.fst measurable_snd.snd.fst
      measurable_fst measurable_snd.snd.snd.snd.fst).sqrt
  have hT : Measurable (fun q : E × MomentObservation J ι => observedMomentTrace prior q.1 q.2) := by
    unfold observedMomentTrace
    exact Tests.measurable_historyTestedTrace prior (fun q : E × MomentObservation J ι => q.2.1) (fun q : E × MomentObservation J ι => q.2.2.1)
      Prod.fst (fun q : E × MomentObservation J ι => q.2.2.2.2.1) measurable_snd.fst measurable_snd.snd.fst
      measurable_fst measurable_snd.snd.snd.snd.fst
  have hδ : Measurable (fun q : E × MomentObservation J ι => q.2.2.2.1 / 200) :=
    measurable_snd.snd.snd.fst.div_const 200
  have hS : Measurable (fun q : E × MomentObservation J ι => q.2.2.2.2.2.momentStatistic) :=
    measurable_momentStatistic.comp measurable_snd.snd.snd.snd.snd
  have hR : Measurable (fun q : E × MomentObservation J ι => q.2.2.2.2.2.traceEstimate) :=
    measurable_momentTrace.comp measurable_snd.snd.snd.snd.snd
  apply measurable_to_prop
  simp only [Set.preimage_singleton_true, ObservedMomentJointBad]
  exact (measurableSet_lt hS ((hF.div_const 2).sub hδ)).union
    ((measurableSet_lt ((hF.const_mul 2).add hδ) hS).union
      (measurableSet_lt ((hF.const_mul 4).add hδ) (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hR.sub hT).norm)))

end SqrtDiffusion.Algorithm.Execution
