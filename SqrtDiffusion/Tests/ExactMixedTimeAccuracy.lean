import SqrtDiffusion.Tests.ExactMixedTime
import SqrtDiffusion.Tests.ExactMomentTest

/-! # Ordered direct mixed-time accuracy from actual reused moment probes

At fixed pre-draw nominal data, the two actual Gaussian arrays supply their
joint moment/trace accuracy before any decisions. The combined false event
allows ordinary moment rejections: only a preceding false decision or a
mixed-time false decision after both accept is exceptional. The global
adaptive chronological kernel consumer is a separate obligation.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem exactMixedTimeBaselineRun_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (exactMixedTimeBaselineRun prior s z δ N gs).momentStatistic =
      (exactMomentTestRun prior s 1 z z δ N gs).momentStatistic ∧
    (exactMixedTimeBaselineRun prior s z δ N gs).traceEstimate =
      (exactMomentTestRun prior s 1 z z δ N gs).traceEstimate := by
  constructor <;> simp [exactMixedTimeBaselineRun, exactMomentTestRun, runExactMoment, runExactMomentCached]

def exactMixedTimeStoredStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ : ℝ) (N : ℕ) (gs : (Fin N → E) × (Fin N → E)) : ℝ :=
  (runExactMixedTimeStored z v (exactMixedTimeBaselineRun prior s z δ N gs.1)
    (exactMixedTimeLookaheadRun prior s z v δ N gs.2)).statistic

theorem measurable_exactMixedTimeBaselineRun_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (δ : ℝ) (N : ℕ) :
    Measurable (fun gs : Fin N → E => (exactMixedTimeBaselineRun prior s z δ N gs).momentStatistic) ∧
    Measurable (fun gs : Fin N → E => (exactMixedTimeBaselineRun prior s z δ N gs).traceEstimate) := by
  have hf : Measurable (Channel.posteriorMean prior s) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  exact ⟨measurable_runExactMomentCached_momentStatistic _ s 1 hf z _ _ δ N,
    measurable_runExactMomentCached_traceEstimate _ s 1 hf z _ _ δ N⟩

theorem measurable_exactMixedTimeLookaheadRun_statistics (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ : ℝ) (N : ℕ) :
    Measurable (fun gs : Fin N → E => (exactMixedTimeLookaheadRun prior s z v δ N gs).momentStatistic) ∧
    Measurable (fun gs : Fin N → E => (exactMixedTimeLookaheadRun prior s z v δ N gs).traceEstimate) := by
  have hf : Measurable (Channel.posteriorMean prior (s + Real.log v)) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  exact ⟨measurable_runExactMomentCached_momentStatistic _ (s + Real.log v) v hf _ _ _ δ N,
    measurable_runExactMomentCached_traceEstimate _ (s + Real.log v) v hf _ _ _ δ N⟩

theorem measurable_exactMixedTimeStoredStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ : ℝ) (N : ℕ) :
    Measurable (exactMixedTimeStoredStatistic prior s z v δ N) := by
  have ht0 := (measurable_exactMixedTimeBaselineRun_statistics prior s z δ N).2.comp
    (measurable_fst : Measurable (Prod.fst : (Fin N → E) × (Fin N → E) → Fin N → E))
  have ht1 := (measurable_exactMixedTimeLookaheadRun_statistics prior s z v δ N).2.comp
    (measurable_snd : Measurable (Prod.snd : (Fin N → E) × (Fin N → E) → Fin N → E))
  change Measurable (fun gs : (Fin N → E) × (Fin N → E) =>
    (v - 1) * ⟪z - Channel.posteriorMean prior s z,
      testedMeanOffset prior s v z (cachedEulerPoint z (Channel.posteriorMean prior s z) v)⟫ -
      (v ^ 2 - 1) / 2 * ((exactMixedTimeLookaheadRun prior s z v δ N gs.2).traceEstimate -
        (exactMixedTimeBaselineRun prior s z δ N gs.1).traceEstimate))
  exact measurable_const.sub ((ht1.sub ht0).const_mul _)

def exactMixedTimeOrderedFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ L ell : ℝ) (N : ℕ) : Set ((Fin N → E) × (Fin N → E)) :=
  let S0 := fun gs : (Fin N → E) × (Fin N → E) =>
    (exactMixedTimeBaselineRun prior s z δ N gs.1).momentStatistic
  let S1 := fun gs : (Fin N → E) × (Fin N → E) =>
    (exactMixedTimeLookaheadRun prior s z v δ N gs.2).momentStatistic
  let F0 := Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s 1 z z))
  let F1 := Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) v)))
  falseDecision S0 (fun _ => F0) 1 L (1 / 4) 3 ∪
    falseDecision S1 (fun _ => F1) 1 L (1 / 4) 3 ∪
    ((acceptance S0 1 L ∩ acceptance S1 1 L) ∩
      falseDecision (exactMixedTimeStoredStatistic prior s z v δ N)
        (fun _ => exactMixedTimeJeffreys prior s z v) 1 ell (1 / 2) 2)

theorem measurableSet_exactMixedTimeOrderedFalseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ L ell : ℝ) (N : ℕ) :
    MeasurableSet (exactMixedTimeOrderedFalseDecision prior s z v δ L ell N) := by
  have hs0 := (measurable_exactMixedTimeBaselineRun_statistics prior s z δ N).1.comp
    (measurable_fst : Measurable (Prod.fst : (Fin N → E) × (Fin N → E) → Fin N → E))
  have hs1 := (measurable_exactMixedTimeLookaheadRun_statistics prior s z v δ N).1.comp
    (measurable_snd : Measurable (Prod.snd : (Fin N → E) × (Fin N → E) → Fin N → E))
  exact ((measurableSet_falseDecision hs0 measurable_const 1 L (1 / 4) 3).union
    (measurableSet_falseDecision hs1 measurable_const 1 L (1 / 4) 3)).union
    (((measurableSet_acceptance hs0 1 L).inter (measurableSet_acceptance hs1 1 L)).inter
      (measurableSet_falseDecision (measurable_exactMixedTimeStoredStatistic prior s z v δ N)
        measurable_const 1 ell (1 / 2) 2))

/-- On the two actual E03 good events, acceptance derives the trace bounds needed by E04. -/
theorem exactMixedTimeStored_decisions_of_joint_good (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (h δ L ell : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hell : 0 < ell) (hmargin : 220 * h * L ≤ ell / 2)
    (N : ℕ) (g0 g1 : Fin N → E)
    (hg0 : g0 ∉ exactMomentJointBad prior s 1 z z δ N)
    (hg1 : g1 ∉ exactMomentJointBad prior s (Real.exp (3 * h)) z
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N)
    (hS0 : (exactMixedTimeBaselineRun prior s z δ N g0).momentStatistic ≤ L)
    (hS1 : (exactMixedTimeLookaheadRun prior s z (Real.exp (3 * h)) δ N g1).momentStatistic ≤ L) :
    (exactMixedTimeStoredStatistic prior s z (Real.exp (3 * h)) δ N (g0, g1) ≤ ell →
      exactMixedTimeJeffreys prior s z (Real.exp (3 * h)) ≤ 2 * ell) ∧
    (exactMixedTimeJeffreys prior s z (Real.exp (3 * h)) ≤ ell / 2 →
      exactMixedTimeStoredStatistic prior s z (Real.exp (3 * h)) δ N (g0, g1) ≤ ell) := by
  have hstat0 := exactMixedTimeBaselineRun_statistics prior s z δ N g0
  have hdec0 := exactMoment_soundness_completeness_of_not_bad prior s 1 z z δ L hδ hδL N g0 hg0
  have hdec1 := exactMoment_soundness_completeness_of_not_bad prior s (Real.exp (3 * h)) z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ L hδ hδL N g1 hg1
  have hF0 := hdec0.1 (hstat0.1 ▸ hS0)
  have hF1 := hdec1.1 hS1
  have ht0 := (exactMoment_joint_accuracy_of_not_bad prior s 1 z z δ N g0 hg0).2.2
  have ht1 := (exactMoment_joint_accuracy_of_not_bad prior s (Real.exp (3 * h)) z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N g1 hg1).2.2
  change |(exactMixedTimeLookaheadRun prior s z (Real.exp (3 * h)) δ N g1).traceEstimate -
    Matrix.trace (testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))| ≤ _ at ht1
  rw [← hstat0.2] at ht0
  have herr := exactMixedTimeTraceStatistic_error_source prior s z h L δ
    (exactMixedTimeBaselineRun prior s z δ N g0).traceEstimate
    (exactMixedTimeLookaheadRun prior s z (Real.exp (3 * h)) δ N g1).traceEstimate
    hh hupper (by linarith) hδ.le hδL (by linarith) (by linarith)
  rw [← runExactMixedTimeStored_actual prior s z (Real.exp (3 * h)) δ N g0 g1] at herr
  have hd := soundness_completeness_of_error
    (exactMixedTimeStoredStatistic prior s z (Real.exp (3 * h)) δ N (g0, g1))
    (exactMixedTimeJeffreys prior s z (Real.exp (3 * h))) 1 ell (1 / 2) 2
    (220 * h * L) herr (by linarith) (by linarith)
  simpa only [one_mul, show (1 / 2 : ℝ) * ell = ell / 2 by ring] using hd

/-- This containment respects execution order and retains both tolerant frontiers. -/
theorem exactMixedTimeOrderedFalseDecision_subset (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (h δ L ell : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hell : 0 < ell) (hmargin : 220 * h * L ≤ ell / 2)
    (N : ℕ) :
    exactMixedTimeOrderedFalseDecision prior s z (Real.exp (3 * h)) δ L ell N ⊆
      (Prod.fst ⁻¹' exactMomentJointBad prior s 1 z z δ N) ∪
        (Prod.snd ⁻¹' exactMomentJointBad prior s (Real.exp (3 * h)) z
          (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N) := by
  intro gs hfalse
  by_contra hbad
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hbad
  have hstat0 := exactMixedTimeBaselineRun_statistics prior s z δ N gs.1
  have hdec0 := exactMoment_soundness_completeness_of_not_bad prior s 1 z z δ L hδ hδL N gs.1 hbad.1
  rw [← hstat0.1] at hdec0
  have hdec1 := exactMoment_soundness_completeness_of_not_bad prior s (Real.exp (3 * h)) z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ L hδ hδL N gs.2 hbad.2
  have hlook : (exactMixedTimeLookaheadRun prior s z (Real.exp (3 * h)) δ N gs.2).momentStatistic =
    (exactMomentTestRun prior s (Real.exp (3 * h)) z
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N gs.2).momentStatistic := rfl
  rw [← hlook] at hdec1
  rcases hfalse with (h0 | h1) | hmix
  · rcases h0 with hs | hc
    · exact not_lt_of_ge (hdec0.1 (by simpa only [one_mul] using hs.1)) hs.2
    · exact not_lt_of_ge (hdec0.2 (by nlinarith [hc.2])) (by simpa only [one_mul] using hc.1)
  · rcases h1 with hs | hc
    · exact not_lt_of_ge (hdec1.1 (by simpa only [one_mul] using hs.1)) hs.2
    · exact not_lt_of_ge (hdec1.2 (by nlinarith [hc.2])) (by simpa only [one_mul] using hc.1)
  · have hd := exactMixedTimeStored_decisions_of_joint_good prior s z h δ L ell hh hupper hδ hδL hell hmargin
      N gs.1 gs.2 hbad.1 hbad.2 (by simpa only [acceptance, Set.mem_ofPred_eq, one_mul] using hmix.1.1)
      (by simpa only [acceptance, Set.mem_ofPred_eq, one_mul] using hmix.1.2)
    rcases hmix.2 with hs | hc
    · exact not_lt_of_ge (hd.1 (by simpa only [one_mul] using hs.1)) hs.2
    · exact not_lt_of_ge (hd.2 (by nlinarith [hc.2])) (by simpa only [one_mul] using hc.1)

/-- Actual fixed-pre-draw source probability, with no assumed trace-accuracy premise. -/
theorem exactMixedTimeOrderedFalseDecision_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s : ℝ) (z : E) (h δ L ell : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hδL : δ ≤ L) (hell : 0 < ell)
    (hmargin : 220 * h * L ≤ ell / 2) (N : ℕ) (hN : 0 < N) :
    ((Measure.pi (fun _ : Fin N => stdGaussian E)).prod (Measure.pi (fun _ : Fin N => stdGaussian E)))
      (exactMixedTimeOrderedFalseDecision prior s z (Real.exp (3 * h)) δ L ell N) ≤
        ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) := by
  let γ := Measure.pi (fun _ : Fin N => stdGaussian E)
  have hfst : MeasurePreserving (Prod.fst : (Fin N → E) × (Fin N → E) → (Fin N → E)) (γ.prod γ) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : (Fin N → E) × (Fin N → E) → (Fin N → E)) (γ.prod γ) γ :=
    measurePreserving_snd
  obtain ⟨hv, hvhi, _, _, _⟩ := exp_three_mul_scale_bounds h hh hupper
  have hb0 := exactMoment_joint_accuracy_probability_le prior hprior hm s 1 (by norm_num) (by norm_num)
    z z δ hδ hδone N hN
  have hb1 := exactMoment_joint_accuracy_probability_le prior hprior hm s (Real.exp (3 * h)) hv hvhi
    z (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ hδ hδone N hN
  have h0 := (hfst.measure_preimage_le (exactMomentJointBad prior s 1 z z δ N)).trans hb0
  have h1 := (hsnd.measure_preimage_le (exactMomentJointBad prior s (Real.exp (3 * h)) z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N)).trans hb1
  calc
    _ ≤ (γ.prod γ) ((Prod.fst ⁻¹' exactMomentJointBad prior s 1 z z δ N) ∪
        (Prod.snd ⁻¹' exactMomentJointBad prior s (Real.exp (3 * h)) z
          (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N)) :=
      measure_mono (exactMixedTimeOrderedFalseDecision_subset prior s z h δ L ell hh hupper hδ hδL hell hmargin N)
    _ ≤ (γ.prod γ) (Prod.fst ⁻¹' exactMomentJointBad prior s 1 z z δ N) +
        (γ.prod γ) (Prod.snd ⁻¹' exactMomentJointBad prior s (Real.exp (3 * h)) z
          (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) δ N) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) + ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) :=
      add_le_add h0 h1
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The actual direct schedule fixes delta and tolerance before the source event bound. -/
theorem exactMixedTimeOrderedFalseDecision_direct_schedule (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
    (s : ℝ) (z : E) (h L L2 : ℝ) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hL2 : 0 < L2) (hlarge : 440 ≤ L2 ^ 3) (hδL : 1 / L2 ^ 2 ≤ L)
    (hschedule : h * L = 1 / L2 ^ 4) (N : ℕ) (hN : 0 < N) :
    ((Measure.pi (fun _ : Fin N => stdGaussian E)).prod (Measure.pi (fun _ : Fin N => stdGaussian E)))
      (exactMixedTimeOrderedFalseDecision prior s z (Real.exp (3 * h)) (1 / L2 ^ 2) L L2⁻¹ N) ≤
        ENNReal.ofReal (8 * Real.exp (-(N : ℝ) / 16)) := by
  have hone : 1 ≤ L2 := by
    by_contra hn
    have hp := pow_lt_pow_left₀ (lt_of_not_ge hn) hL2.le (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at hp
    linarith
  have hδone : 1 / L2 ^ 2 ≤ 1 := (div_le_one (pow_pos hL2 2)).mpr (by nlinarith)
  exact exactMixedTimeOrderedFalseDecision_probability_le prior hprior hm s z h (1 / L2 ^ 2) L L2⁻¹
    hh hupper (by positivity) hδone hδL (inv_pos.mpr hL2)
    (exactMixedTime_direct_schedule_margin h L L2 hL2 hschedule hlarge) N hN

end SqrtDiffusion.Tests
