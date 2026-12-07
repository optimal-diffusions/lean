import SqrtDiffusion.Tests.PosteriorMomentMatrixIntegral
import SqrtDiffusion.Tests.ExactMomentRun
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy

/-! # Direct exact-score mixed-time statistic from stored traces

The source `eq:exact-mixed-time-identity` has no parity remainder. Both
nominal means and traces are actual outputs of the preceding moment runs.
Computing the mixed statistic records no additional score evaluations.
Joint Gaussian accuracy and ordered false decisions are proved separately.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def exactMixedTimeTraceStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v T0 T1 : ℝ) : ℝ :=
  (v - 1) * ⟪z - Channel.posteriorMean prior s z,
    testedMeanOffset prior s v z (cachedEulerPoint z (Channel.posteriorMean prior s z) v)⟫ -
    (v ^ 2 - 1) / 2 * (T1 - T0)

def exactMixedTimeJeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v : ℝ) : ℝ :=
  (jeffreysDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + Real.log v)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) v))).toReal

theorem testedMeanOffset_baseline (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) : testedMeanOffset prior s 1 z z = 0 := by
  simp [testedMeanOffset, testedBaseMean]

/-- Finite actual Jeffreys divergence, before its real-valued identity. -/
theorem exactMixedTimeJeffreys_finite (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v : ℝ) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v)
        (cachedEulerPoint z (Channel.posteriorMean prior s z) v)) ≠ ∞ :=
  jeffreys_mixedTime_ne_top prior s z (Channel.posteriorMean prior s z) v

/-- The actual second-moment traces give exactly the direct source identity. -/
theorem exactMixedTimeJeffreys_eq_traceStatistic (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v : ℝ) (hv : 0 < v) :
    exactMixedTimeJeffreys prior s z v = exactMixedTimeTraceStatistic prior s z v
      (Matrix.trace (testedSecondMomentMatrix prior s 1 z z))
      (Matrix.trace (testedSecondMomentMatrix prior s v z
        (cachedEulerPoint z (Channel.posteriorMean prior s z) v))) := by
  rw [exactMixedTimeJeffreys, toReal_jeffreys_mixedTime prior s z _ hv]
  rw [exactMixedTimeTraceStatistic, trace_testedSecondMomentMatrix,
    trace_testedSecondMomentMatrix, testedMeanOffset_at_euler,
    testedBaseCovariance_at_euler prior s v hv z]
  have hbase := testedBaseCovariance_at_euler prior s 1 (by norm_num) z
  have hz : cachedEulerPoint z (Channel.posteriorMean prior s z) 1 = z := by
    simp [cachedEulerPoint]
  rw [hz] at hbase
  rw [hbase, testedMeanOffset_baseline]
  have hzero : mixedTimeMeanOffset prior s z (Channel.posteriorMean prior s z) 1 = 0 := by
    simp [mixedTimeMeanOffset, cachedEulerPoint]
  rw [hzero]
  simp only [sub_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, cachedResidual]
  ring

/-- Arbitrary trace values: this helper does not assume or supply their accuracy. -/
theorem exactMixedTimeTraceStatistic_error (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v T0 T1 : ℝ) (hv : 1 ≤ v) :
    |exactMixedTimeTraceStatistic prior s z v T0 T1 - exactMixedTimeJeffreys prior s z v| ≤
      (v ^ 2 - 1) / 2 *
        (|T1 - Matrix.trace (testedSecondMomentMatrix prior s v z
          (cachedEulerPoint z (Channel.posteriorMean prior s z) v))| +
          |T0 - Matrix.trace (testedSecondMomentMatrix prior s 1 z z)|) := by
  rw [exactMixedTimeJeffreys_eq_traceStatistic prior s z v (by linarith)]
  let A0 := Matrix.trace (testedSecondMomentMatrix prior s 1 z z)
  let A1 := Matrix.trace (testedSecondMomentMatrix prior s v z
    (cachedEulerPoint z (Channel.posteriorMean prior s z) v))
  have hc : 0 ≤ (v ^ 2 - 1) / 2 := by nlinarith
  have heq : exactMixedTimeTraceStatistic prior s z v T0 T1 -
      exactMixedTimeTraceStatistic prior s z v A0 A1 =
      -((v ^ 2 - 1) / 2) * ((T1 - A1) - (T0 - A0)) := by
    unfold exactMixedTimeTraceStatistic
    ring
  change |exactMixedTimeTraceStatistic prior s z v T0 T1 -
    exactMixedTimeTraceStatistic prior s z v A0 A1| ≤ _
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc

/-- Numerical assembly only; the actual probe consumer derives both trace bounds. -/
theorem exactMixedTimeTraceStatistic_error_source (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (h L δ T0 T1 : ℝ) (hh : 0 ≤ h)
    (hupper : 3 * h ≤ Real.log 2) (hL : 0 ≤ L) (_hδ : 0 ≤ δ) (hδL : δ ≤ L)
    (hT0 : |T0 - Matrix.trace (testedSecondMomentMatrix prior s 1 z z)| ≤ 12 * L + δ / 200)
    (hT1 : |T1 - Matrix.trace (testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))| ≤
        12 * L + δ / 200) :
    |exactMixedTimeTraceStatistic prior s z (Real.exp (3 * h)) T0 T1 -
      exactMixedTimeJeffreys prior s z (Real.exp (3 * h))| ≤ 220 * h * L := by
  obtain ⟨hv, _, _, _, hv2⟩ := exp_three_mul_scale_bounds h hh hupper
  have hq : (Real.exp (3 * h) ^ 2 - 1) / 2 ≤ 9 * h := by linarith
  have hs : |T1 - Matrix.trace (testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))| +
      |T0 - Matrix.trace (testedSecondMomentMatrix prior s 1 z z)| ≤ (24 + 1 / 100) * L := by
    linarith
  calc
    _ ≤ (Real.exp (3 * h) ^ 2 - 1) / 2 *
        (|T1 - Matrix.trace (testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
          (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))| +
          |T0 - Matrix.trace (testedSecondMomentMatrix prior s 1 z z)|) :=
      exactMixedTimeTraceStatistic_error prior s z _ T0 T1 hv
    _ ≤ 9 * h * ((24 + 1 / 100) * L) :=
      mul_le_mul hq hs (by positivity) (by positivity)
    _ ≤ 220 * h * L := by nlinarith [mul_nonneg hh hL]

structure ExactMixedTimeRun where
  statistic : ℝ
  evaluations : List (Oracle.ScoreEvaluation (ι := ι))

def runExactMixedTimeStored (z : E) (v : ℝ) {N0 N1 : ℕ}
    (r0 : ExactMomentRun (ι := ι) N0) (r1 : ExactMomentRun (ι := ι) N1) :
    ExactMixedTimeRun (ι := ι) :=
  ⟨(v - 1) * ⟪z - r0.nominalMean, r1.offset⟫ -
    (v ^ 2 - 1) / 2 * (r1.traceEstimate - r0.traceEstimate), []⟩

theorem runExactMixedTimeStored_count (z : E) (v : ℝ) {N0 N1 : ℕ}
    (r0 : ExactMomentRun (ι := ι) N0) (r1 : ExactMomentRun (ι := ι) N1) :
    (runExactMixedTimeStored z v r0 r1).evaluations.length = 0 := rfl

def exactMixedTimeBaselineRun (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) : ExactMomentRun (ι := ι) N :=
  runExactMomentCached (Channel.posteriorMean prior) s 1 z
    (Channel.posteriorMean prior s z) (Channel.posteriorMean prior s z) δ N gs

def exactMixedTimeLookaheadRun (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ : ℝ) (N : ℕ) (gs : Fin N → E) : ExactMomentRun (ι := ι) N :=
  runExactMoment (Channel.posteriorMean prior) (s + Real.log v) v
    (cachedEulerPoint z (Channel.posteriorMean prior s z) v)
    (Channel.posteriorMean prior s z) δ N gs

theorem runExactMixedTimeStored_actual (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (v δ : ℝ) (N : ℕ) (g0 g1 : Fin N → E) :
    (runExactMixedTimeStored z v (exactMixedTimeBaselineRun prior s z δ N g0)
      (exactMixedTimeLookaheadRun prior s z v δ N g1)).statistic =
      exactMixedTimeTraceStatistic prior s z v
        (exactMixedTimeBaselineRun prior s z δ N g0).traceEstimate
        (exactMixedTimeLookaheadRun prior s z v δ N g1).traceEstimate := rfl

/-- The direct schedule proves the numerical margin used by the actual test. -/
theorem exactMixedTime_direct_schedule_margin (h L L2 : ℝ) (hL2 : 0 < L2)
    (hschedule : h * L = 1 / L2 ^ 4) (hlarge : 440 ≤ L2 ^ 3) :
    220 * h * L ≤ L2⁻¹ / 2 := by
  rw [mul_assoc, hschedule]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [show 220 * (1 / L2 ^ 4) * 2 = 440 / L2 ^ 4 by ring]
  apply (div_le_iff₀ (pow_pos hL2 4)).mpr
  have hcancel : L2⁻¹ * L2 ^ 4 = L2 ^ 3 := by field_simp
  rw [hcancel]
  exact hlarge

end SqrtDiffusion.Tests
