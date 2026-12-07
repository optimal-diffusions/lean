import SqrtDiffusion.Tests.MixedTimeJoint
import SqrtDiffusion.Oracle.BridgeScoreTransfer

/-! # Score perturbation at the same four mixed-time queries

Only returned field values change: the computed cache and signed query points
stay identical. The four projections retain the source's bridge cancellation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Raw approximate offset with the exact component's query, scale, and cache. -/
def mixedTimeApproximateOffset (field : ℝ → E → E) (s : ℝ) (z cache : E)
    (v a : ℝ) (g : E) : E :=
  (mixedTimeQueryScale v a)⁻¹ • field (s + Real.log (mixedTimeQueryScale v a))
    (mixedTimeQuery z cache v a g) - cache

/-- Actual approximate component; no clipping or cache replacement is performed. -/
def approximateMixedTimeComponent (field : ℝ → E → E) (s : ℝ) (z cache : E)
    (v a : ℝ) (g : E) : ℝ :=
  ⟪cachedResidual z cache, (1 / 2 : ℝ) • (mixedTimeApproximateOffset field s z cache v a g +
    mixedTimeApproximateOffset field s z cache v a (-g))⟫ -
    v / (2 * Real.sqrt a) * ⟪g, mixedTimeApproximateOffset field s z cache v a g -
      mixedTimeApproximateOffset field s z cache v a (-g)⟫

/-- Bridge coefficient using the actual nominal point and signed query point. -/
def mixedTimeBridge (z cache : E) (v a : ℝ) (g : E) : E :=
  (Real.sqrt a)⁻¹ • (mixedTimeQueryScale v a • cachedEulerPoint z cache v -
    v • mixedTimeQuery z cache v a g)

omit [Fintype ι] in
/-- The cached residual and Gaussian direction combine with the source's minus sign. -/
theorem mixedTimeBridge_eq (z cache g : E) (v a : ℝ) (ha : 0 < a) :
    mixedTimeBridge z cache v a g = (mixedTimeQueryScale v a)⁻¹ •
      (Real.sqrt a • cachedResidual z cache - v • g) := by
  have hw := (mixedTimeQueryScale_pos (v := v) ha).ne'
  have hs := (Real.sqrt_pos.mpr ha).ne'
  have hw₂ : mixedTimeQueryScale v a ^ 2 = v ^ 2 + a :=
    Real.sq_sqrt (by nlinarith [sq_nonneg v])
  unfold mixedTimeBridge mixedTimeQuery cachedEulerPoint cachedResidual
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hw, hs]
  rw [hw₂]
  ring_nf
  rw [Real.sq_sqrt ha.le]
  ring

/-- Normalized score error at the exact same later query. -/
def mixedTimeQueryError (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ) (z cache : E)
    (v a : ℝ) (g : E) : E :=
  field (s + Real.log (mixedTimeQueryScale v a)) (mixedTimeQuery z cache v a g) -
    Channel.posteriorMean prior (s + Real.log (mixedTimeQueryScale v a))
      (mixedTimeQuery z cache v a g)

/-- The scalar projection that transfers without a dimension factor. -/
def mixedTimeScoreProjection (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ) (z cache : E)
    (v a : ℝ) (g : E) : ℝ :=
  ⟪mixedTimeBridge z cache v a g, mixedTimeQueryError prior field s z cache v a g⟫

/-- The offset's error replaces only the actual returned field value. -/
theorem mixedTimeApproximateOffset_sub_exact (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ)
    (z cache : E) (v a : ℝ) (g : E) :
    mixedTimeApproximateOffset field s z cache v a g - mixedTimeExactOffset prior s z cache v a g =
      (mixedTimeQueryScale v a)⁻¹ • mixedTimeQueryError prior field s z cache v a g := by
  unfold mixedTimeApproximateOffset mixedTimeExactOffset mixedTimeQueryError
  module

/-- The component's exact two signed projections, including both inverse rescalings. -/
theorem approximateMixedTimeComponent_sub_exact (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ)
    (z cache g : E) (v a : ℝ) (ha : 0 < a) :
    approximateMixedTimeComponent field s z cache v a g - exactMixedTimeComponent prior s z cache v a g =
      (mixedTimeScoreProjection prior field s z cache v a g +
        mixedTimeScoreProjection prior field s z cache v a (-g)) / (2 * Real.sqrt a) := by
  have hoff (g' : E) : mixedTimeApproximateOffset field s z cache v a g' =
      mixedTimeExactOffset prior s z cache v a g' +
        (mixedTimeQueryScale v a)⁻¹ • mixedTimeQueryError prior field s z cache v a g' := by
    have h := mixedTimeApproximateOffset_sub_exact prior field s z cache v a g'
    simpa only [add_comm] using (sub_eq_iff_eq_add).mp h
  unfold approximateMixedTimeComponent exactMixedTimeComponent mixedTimeScoreProjection
  rw [hoff g, hoff (-g), mixedTimeBridge_eq z cache g v a ha,
    mixedTimeBridge_eq z cache (-g) v a ha]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_left,
    inner_sub_left, inner_neg_left, RCLike.conj_to_real]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (mixedTimeQueryScale_pos (v := v) ha).ne']
  ring

/-- Computed mixed-time statistic on the same pair of Gaussian directions. -/
def approximateMixedTimeStatistic (field : ℝ → E → E) (s : ℝ) (z cache : E)
    (v a : ℝ) (g : E × E) : ℝ :=
  (v - 1) * (approximateMixedTimeComponent field s z cache v a g.2 -
    approximateMixedTimeComponent field s z cache 1 a g.1)

/-- The source's four-term identity, with later-minus-baseline signs. -/
theorem approximateMixedTimeStatistic_sub_exact (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ)
    (z cache : E) (v a : ℝ) (g : E × E) (ha : 0 < a) :
    approximateMixedTimeStatistic field s z cache v a g - exactMixedTimeStatistic prior s z cache v a g =
      (v - 1) / (2 * Real.sqrt a) *
        (mixedTimeScoreProjection prior field s z cache v a g.2 +
          mixedTimeScoreProjection prior field s z cache v a (-g.2) -
          mixedTimeScoreProjection prior field s z cache 1 a g.1 -
          mixedTimeScoreProjection prior field s z cache 1 a (-g.1)) := by
  unfold approximateMixedTimeStatistic exactMixedTimeStatistic
  have hv := approximateMixedTimeComponent_sub_exact prior field s z cache g.2 v a ha
  have h0 := approximateMixedTimeComponent_sub_exact prior field s z cache g.1 1 a ha
  linear_combination (v - 1) * hv - (v - 1) * h0

private lemma four_projection_sq_le (A B C D : ℝ) :
    (A + B - C - D) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (A + C), sq_nonneg (A + D),
    sq_nonneg (B + C), sq_nonneg (B + D), sq_nonneg (C - D)]

/-- Four-term Cauchy–Schwarz preserves the coefficient `(v-1)²/a` exactly. -/
theorem approximateMixedTimeStatistic_error_sq_le (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) (s : ℝ)
    (z cache : E) (v a : ℝ) (g : E × E) (ha : 0 < a) :
    (approximateMixedTimeStatistic field s z cache v a g -
      exactMixedTimeStatistic prior s z cache v a g) ^ 2 ≤
      (v - 1) ^ 2 / a *
        (mixedTimeScoreProjection prior field s z cache v a g.2 ^ 2 +
          mixedTimeScoreProjection prior field s z cache v a (-g.2) ^ 2 +
          mixedTimeScoreProjection prior field s z cache 1 a g.1 ^ 2 +
          mixedTimeScoreProjection prior field s z cache 1 a (-g.1) ^ 2) := by
  rw [approximateMixedTimeStatistic_sub_exact prior field s z cache v a g ha]
  let A := mixedTimeScoreProjection prior field s z cache v a g.2
  let B := mixedTimeScoreProjection prior field s z cache v a (-g.2)
  let C := mixedTimeScoreProjection prior field s z cache 1 a g.1
  let D := mixedTimeScoreProjection prior field s z cache 1 a (-g.1)
  change ((v - 1) / (2 * Real.sqrt a) * (A + B - C - D)) ^ 2 ≤
    (v - 1) ^ 2 / a * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2)
  rw [show ((v - 1) / (2 * Real.sqrt a) * (A + B - C - D)) ^ 2 =
      ((v - 1) ^ 2 / a) * ((A + B - C - D) ^ 2 / 4) by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt ha.le]
    ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [four_projection_sq_le A B C D]

end SqrtDiffusion.Tests
