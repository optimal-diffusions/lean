import SqrtDiffusion.Tests.MixedTimeGeometry
import SqrtDiffusion.Oracle.ApproximateEstimates

/-! # Actual Euler look-ahead mean displacement statistic

The tested quantity and statistic share the same stored computed cache and
Euler query point. Reverse triangle introduces no extra cache-error term.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def meanDisplacementStatistic (field : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ)
    (g : E × E) : ℝ :=
  ‖v⁻¹ • (Oracle.runEstimate .coarse field (s + Real.log v) a
    (cachedEulerPoint z cache v) g.1 g.2).value - cache‖

def meanDisplacementTarget (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z cache : E) (v : ℝ) : ℝ :=
  ‖v⁻¹ • Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v) - cache‖

/-- The actual statistic is measurable as a function of both original fresh noises. -/
theorem measurable_meanDisplacementStatistic (field : ℝ → E → E)
    (hfield : Measurable (Function.uncurry field)) (s : ℝ) (z cache : E) (v a : ℝ) :
    Measurable (meanDisplacementStatistic field s z cache v a) :=
  ((Oracle.measurable_fixed_runEstimate_value .coarse hfield (s + Real.log v) a
    (cachedEulerPoint z cache v)).const_smul v⁻¹ |>.sub measurable_const).norm

/-- Actual target measurability keeps the cache and Euler observation unchanged. -/
theorem measurable_meanDisplacementTarget (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) : Measurable (fun p : E × E => meanDisplacementTarget prior s p.1 p.2 v) := by
  have hp : Measurable (fun p : E × E => (s + Real.log v, cachedEulerPoint p.1 p.2 v)) := by
    unfold cachedEulerPoint
    fun_prop
  exact (((Oracle.measurable_posteriorMean prior).comp hp).const_smul v⁻¹ |>.sub measurable_snd).norm

/-- Same-cache statistic error is exactly controlled by the returned estimate error and `v⁻¹`. -/
theorem meanDisplacementStatistic_error_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ) (hv : 0 < v) (g : E × E) :
    |meanDisplacementStatistic field s z cache v a g - meanDisplacementTarget prior s z cache v| ≤
      v⁻¹ * ‖(Oracle.runEstimate .coarse field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 g.2).value -
        Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)‖ := by
  let mx := (Oracle.runEstimate .coarse field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 g.2).value
  let m := Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)
  have h := abs_norm_sub_norm_le (v⁻¹ • mx - cache) (v⁻¹ • m - cache)
  have heq : (v⁻¹ • mx - cache) - (v⁻¹ • m - cache) = v⁻¹ • (mx - m) := by module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)] at h
  exact h

/-- For the look-ahead scale `v>=1`, the inverse scale cannot amplify this error. -/
theorem meanDisplacementStatistic_error_le_of_one_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s : ℝ) (z cache : E) (v a : ℝ) (hv : 1 ≤ v) (g : E × E) :
    |meanDisplacementStatistic field s z cache v a g - meanDisplacementTarget prior s z cache v| ≤
      ‖(Oracle.runEstimate .coarse field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 g.2).value -
        Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)‖ := by
  have hvpos : 0 < v := by linarith
  apply (meanDisplacementStatistic_error_le prior field s z cache v a hvpos g).trans
  have hinv : v⁻¹ ≤ 1 := by rw [inv_le_one₀ hvpos]; exact hv
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

omit [Fintype ι] in
/-- The statistic reuses the coarse estimate's two score evaluations. -/
theorem meanDisplacementStatistic_estimate_count (field : ℝ → E → E) (s : ℝ)
    (z cache : E) (v a : ℝ) (g : E × E) :
    (Oracle.runEstimate .coarse field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 g.2).evaluations.length = 2 :=
  Oracle.runEstimate_coarse_count _ _ _ _ _ _

end SqrtDiffusion.Tests
