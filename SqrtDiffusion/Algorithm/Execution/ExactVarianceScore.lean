import SqrtDiffusion.Algorithm.Execution.CoarsePrefixSemantics
import SqrtDiffusion.Tests.ExactTestHistory

/-! # The genuine physical score indexed by variance, not normalized time -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Off positive variances this is just a total extension; calls always use exp(-2u). -/
def exactVarianceScore (prior : Measure E) [IsFiniteMeasure prior] (a : ℝ) (x : E) : E :=
  Oracle.physicalScore prior (-(1 / 2) * Real.log a) x

theorem exactVarianceScore_at_time (prior : Measure E) [IsFiniteMeasure prior]
    (u : ℝ) (x : E) :
    exactVarianceScore prior (Oracle.noiseVariance u) x = Oracle.physicalScore prior u x := by
  unfold exactVarianceScore Oracle.noiseVariance
  rw [Real.log_exp]
  congr 1
  ring

theorem normalizedField_exactVarianceScore (prior : Measure E) [IsFiniteMeasure prior] :
    Oracle.normalizedField (exactVarianceScore prior) = Channel.posteriorMean prior := by
  funext u x
  rw [Oracle.normalizedField, exactVarianceScore_at_time, ← Oracle.physical_tweedie]

theorem measurable_exactVarianceScore (prior : Measure E) [IsProbabilityMeasure prior] :
    Measurable (Function.uncurry (exactVarianceScore prior)) := by
  have ht : Measurable (fun p : ℝ × E => -(1 / 2 : ℝ) * Real.log p.1) := by fun_prop
  have hn : Measurable (fun p : ℝ × E => Oracle.noiseScale (-(1 / 2) * Real.log p.1)) := by
    unfold Oracle.noiseScale
    fun_prop
  have hm := Channel.measurable_posteriorMean prior |>.comp
    (ht.prodMk (hn.inv.smul measurable_snd))
  exact hn.inv.smul (hm.sub (hn.inv.smul measurable_snd))

theorem variance_score_log_density (prior : Measure E) [IsProbabilityMeasure prior]
    (hp : MemLp id 2 prior) (a : ℝ) (_ha : 0 < a) (x : E) :
    HasFDerivAt (fun y => Real.log (Oracle.physicalOutputDensity prior (-(1 / 2) * Real.log a) y))
      (innerSL ℝ (exactVarianceScore prior a x)) x :=
  Oracle.hasFDerivAt_log_physicalOutputDensity prior hp _ x

theorem prefixBaseline_exact (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) (δ : ℝ) (N : ℕ) (g0 : Fin N → E) :
    prefixBaseline (exactVarianceScore prior) s z δ N g0 =
      Tests.exactMixedTimeBaselineRun prior s z δ N g0 := by
  simp only [prefixBaseline, normalizedField_exactVarianceScore, Tests.exactMixedTimeBaselineRun]

theorem prefixEuler_exact (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) : prefixEuler (exactVarianceScore prior) s h z =
      Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)) := by
  simp [prefixEuler, normalizedField_exactVarianceScore, Predictor.directEulerCurve, Tests.cachedEulerPoint]

theorem prefixLookahead_exact (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (δ : ℝ) (N : ℕ) (g1 : Fin N → E) :
    prefixLookahead (exactVarianceScore prior) s h z δ N g1 =
      Tests.exactMixedTimeLookaheadRun prior s z (Real.exp (3 * h)) δ N g1 := by
  simp only [prefixLookahead, normalizedField_exactVarianceScore, prefixEuler_exact,
    Tests.exactMixedTimeLookaheadRun, Real.log_exp]

end SqrtDiffusion.Algorithm.Execution
