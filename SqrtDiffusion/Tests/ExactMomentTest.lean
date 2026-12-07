import SqrtDiffusion.Tests.ExactMomentProbeAccuracy
import SqrtDiffusion.Tests.TolerantDecision

/-! # Actual joint norm/trace accuracy of the direct exact-score moment test -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def exactMomentJointBad (μ : Measure E) [IsProbabilityMeasure μ] (s v : ℝ)
    (z x : E) (δ : ℝ) (N : ℕ) : Set (Fin N → E) :=
  {gs | (exactMomentTestRun μ s v z x δ N gs).momentStatistic <
      Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) / 2 - δ / 200 ∨
    2 * Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) + δ / 200 <
      (exactMomentTestRun μ s v z x δ N gs).momentStatistic ∨
    4 * Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) + δ / 200 <
      |(exactMomentTestRun μ s v z x δ N gs).traceEstimate - Matrix.trace (testedSecondMomentMatrix μ s v z x)|}

theorem exactMoment_joint_accuracy_of_not_bad (μ : Measure E) [IsProbabilityMeasure μ]
    (s v : ℝ) (z x : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E)
    (hgood : gs ∉ exactMomentJointBad μ s v z x δ N) :
    Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) / 2 - δ / 200 ≤
      (exactMomentTestRun μ s v z x δ N gs).momentStatistic ∧
    (exactMomentTestRun μ s v z x δ N gs).momentStatistic ≤
      2 * Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) + δ / 200 ∧
    |(exactMomentTestRun μ s v z x δ N gs).traceEstimate - Matrix.trace (testedSecondMomentMatrix μ s v z x)| ≤
      4 * Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) + δ / 200 := by
  simpa only [exactMomentJointBad, Set.mem_ofPred_eq, not_or, not_lt] using hgood

/-- The final source event uses actual finite differences and the original independent Gaussian array. -/
theorem exactMoment_joint_accuracy_probability_le (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (s v : ℝ) (hv : 1 ≤ v) (_hvhi : v ≤ 2) (z x : E) (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) (exactMomentJointBad μ s v z x δ N) ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) := by
  classical
  let A := testedSecondMomentMatrix μ s v z x
  let idealBad : Set (Fin N → E) := {gs |
    gaussianProbeMomentSq A N gs < Posterior.frobeniusSq A / 2 ∨
    13 * Posterior.frobeniusSq A / 8 < gaussianProbeMomentSq A N gs ∨
    4 * Real.sqrt (Posterior.frobeniusSq A) < |gaussianArrayQuadratic A N gs - Matrix.trace A|}
  have hsub : exactMomentJointBad μ s v z x δ N ⊆ idealBad := by
    intro gs hg
    by_contra hnot
    change ¬(gaussianProbeMomentSq A N gs < Posterior.frobeniusSq A / 2 ∨
      13 * Posterior.frobeniusSq A / 8 < gaussianProbeMomentSq A N gs ∨
      4 * Real.sqrt (Posterior.frobeniusSq A) < |gaussianArrayQuadratic A N gs - Matrix.trace A|) at hnot
    rcases not_or.mp hnot with ⟨hlo, hrest⟩
    rcases not_or.mp hrest with ⟨hup, htr⟩
    have hroot := gaussian_probe_moment_sqrt_bounds A N gs (le_of_not_gt hlo) (le_of_not_gt hup)
    have herr := exactMomentTestRun_statistics_accuracy μ hμ hm s v hv z x δ hδ hδone N hN gs
    have htrace : |(exactMomentTestRun μ s v z x δ N gs).traceEstimate - Matrix.trace A| ≤
        |(exactMomentTestRun μ s v z x δ N gs).traceEstimate - gaussianArrayQuadratic A N gs| +
          |gaussianArrayQuadratic A N gs - Matrix.trace A| := by
      calc
        _ = |((exactMomentTestRun μ s v z x δ N gs).traceEstimate - gaussianArrayQuadratic A N gs) +
          (gaussianArrayQuadratic A N gs - Matrix.trace A)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    change (exactMomentTestRun μ s v z x δ N gs).momentStatistic < Real.sqrt (Posterior.frobeniusSq A) / 2 - δ / 200 ∨
      2 * Real.sqrt (Posterior.frobeniusSq A) + δ / 200 < (exactMomentTestRun μ s v z x δ N gs).momentStatistic ∨
      4 * Real.sqrt (Posterior.frobeniusSq A) + δ / 200 < |(exactMomentTestRun μ s v z x δ N gs).traceEstimate - Matrix.trace A| at hg
    have he := abs_le.mp herr.1
    rcases hg with hlo' | hup' | htr'
    · linarith only [hlo', he.1, hroot.1]
    · linarith only [hup', he.2, hroot.2]
    · linarith only [htr', htrace, herr.2, le_of_not_gt htr]
  exact (measure_mono hsub).trans (gaussian_probe_joint_accuracy A (testedSecondMomentMatrix_posSemidef μ s v z x) N hN)

/-- The actual common-step statistic and trace give a measurable joint exceptional set. -/
theorem measurableSet_exactMomentJointBad (μ : Measure E) [IsProbabilityMeasure μ]
    (s v : ℝ) (z x : E) (δ : ℝ) (N : ℕ) : MeasurableSet (exactMomentJointBad μ s v z x δ N) := by
  have hf : Measurable (Channel.posteriorMean μ (s + Real.log v)) :=
    (Channel.measurable_posteriorMean μ).comp (measurable_const.prodMk measurable_id)
  have hs := measurable_runExactMomentCached_momentStatistic (Channel.posteriorMean μ) (s + Real.log v) v hf x
    (Channel.posteriorMean μ s z) (Channel.posteriorMean μ (s + Real.log v) x) δ N
  have ht := measurable_runExactMomentCached_traceEstimate (Channel.posteriorMean μ) (s + Real.log v) v hf x
    (Channel.posteriorMean μ s z) (Channel.posteriorMean μ (s + Real.log v) x) δ N
  change Measurable (fun gs => (exactMomentTestRun μ s v z x δ N gs).momentStatistic) at hs
  change Measurable (fun gs => (exactMomentTestRun μ s v z x δ N gs).traceEstimate) at ht
  exact (measurableSet_lt hs measurable_const).union
    ((measurableSet_lt measurable_const hs).union
      (measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (ht.sub (measurable_const (a := Matrix.trace (testedSecondMomentMatrix μ s v z x)))).norm)))

/-- On the same joint accuracy event, both source acceptance directions follow. -/
theorem exactMoment_soundness_completeness_of_not_bad (μ : Measure E) [IsProbabilityMeasure μ]
    (s v : ℝ) (z x : E) (δ L : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L)
    (N : ℕ) (gs : Fin N → E) (hgood : gs ∉ exactMomentJointBad μ s v z x δ N) :
    ((exactMomentTestRun μ s v z x δ N gs).momentStatistic ≤ L →
      Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) ≤ 3 * L) ∧
    (Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x)) ≤ L / 4 →
      (exactMomentTestRun μ s v z x δ N gs).momentStatistic ≤ L) := by
  have hactual := exactMoment_joint_accuracy_of_not_bad μ s v z x δ N gs hgood
  constructor <;> intro h <;> linarith

/-- Both false decisions have the actual joint Gaussian probability from original source hypotheses. -/
theorem exactMoment_falseDecision_probability_le (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (s v : ℝ) (hv : 1 ≤ v) (hvhi : v ≤ 2) (z x : E) (δ L : ℝ) (hδ : 0 < δ)
    (hδone : δ ≤ 1) (hδL : δ ≤ L) (N : ℕ) (hN : 0 < N) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) (falseDecision
      (fun gs => (exactMomentTestRun μ s v z x δ N gs).momentStatistic)
      (fun _ => Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x))) 1 L (1 / 4) 3) ≤
      ENNReal.ofReal (4 * Real.exp (-(N : ℝ) / 16)) := by
  have hsub : falseDecision
      (fun gs => (exactMomentTestRun μ s v z x δ N gs).momentStatistic)
      (fun _ => Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix μ s v z x))) 1 L (1 / 4) 3 ⊆
      exactMomentJointBad μ s v z x δ N := by
    intro gs hfalse
    by_contra hgood
    have hdec := exactMoment_soundness_completeness_of_not_bad μ s v z x δ L hδ hδL N gs hgood
    rcases hfalse with hs | hc
    · exact not_lt_of_ge (hdec.1 (by simpa only [one_mul] using hs.1)) hs.2
    · have hh := hdec.2 (by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hc.2)
      exact not_lt_of_ge hh (by simpa only [one_mul] using hc.1)
  exact (measure_mono hsub).trans (exactMoment_joint_accuracy_probability_le μ hμ hm s v hv hvhi z x δ hδ hδone N hN)

end SqrtDiffusion.Tests
