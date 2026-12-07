import SqrtDiffusion.Tests.MixedTimeGeometry
import SqrtDiffusion.Posterior.GaussianMatchedWeights
import SqrtDiffusion.Posterior.EulerTiltExponent

/-!
# Exponential moment transfer to the computed cached residual

The cached residual is not the actual posterior residual. A deterministic
comparison transfers genuine exponential integrability and expectation bounds
from the actual centered normalized posterior fluctuation, with coefficient
c0/2 and the explicit exp(c0 D) loss.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fluctuationStatistic (r U : E) : ℝ := ‖U‖ ^ 2 + |⟪r, U⟫|

/-- Direct adapter to the released T3 matched-mean/conditioning statistic. -/
theorem fluctuationStatistic_eq_matchedMeanStatistic (r U : E) :
    fluctuationStatistic r U = Posterior.matchedMeanStatistic r U := rfl

theorem fluctuationStatistic_nonneg (r U : E) : 0 ≤ fluctuationStatistic r U :=
  add_nonneg (sq_nonneg _) (abs_nonneg _)

theorem fluctuationStatistic_scale_mono (r U : E) {v : ℝ} (hv : 1 ≤ v) :
    fluctuationStatistic r U ≤ fluctuationStatistic r (v • U) := by
  unfold fluctuationStatistic
  rw [norm_smul, Real.norm_eq_abs, inner_smul_right, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v)]
  nlinarith [sq_nonneg ‖U‖, abs_nonneg ⟪r, U⟫, sq_nonneg (v - 1)]

/-- Cauchy–Schwarz and Young with the actual scale-factor bounds. -/
theorem fluctuationStatistic_cached_le (r ζ U : E) {v L : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hζ : ‖ζ‖ ^ 2 ≤ L) :
    fluctuationStatistic (r + v • ζ) U ≤
      (3 / 2 : ℝ) * fluctuationStatistic r (v • U) + 2 * L := by
  have hv : 0 ≤ v := by linarith
  have hinner : |⟪v • ζ, U⟫| ≤ 2 * ‖ζ‖ * ‖U‖ := by
    calc
      _ ≤ ‖v • ζ‖ * ‖U‖ := abs_real_inner_le_norm _ _
      _ = v * ‖ζ‖ * ‖U‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
      _ ≤ 2 * ‖ζ‖ * ‖U‖ := by gcongr
  have hyoung : |⟪v • ζ, U⟫| ≤ ‖U‖ ^ 2 / 2 + 2 * L := by
    nlinarith [sq_nonneg (‖U‖ - 2 * ‖ζ‖)]
  have htri := abs_add_le ⟪r, U⟫ ⟪v • ζ, U⟫
  rw [← inner_add_left] at htri
  have hscale := fluctuationStatistic_scale_mono r U hvlo
  unfold fluctuationStatistic at *
  nlinarith [abs_nonneg ⟪r, U⟫]

/-- The new moment coefficient and the fixed exponential loss are both explicit. -/
theorem exp_cached_statistic_le (r ζ U : E) {v L D c0 : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hζ : ‖ζ‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0) :
    Real.exp ((c0 / 2) * fluctuationStatistic (r + v • ζ) U) ≤
      Real.exp (c0 * D) * Real.exp (c0 * fluctuationStatistic r (v • U)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs := fluctuationStatistic_cached_le r ζ U hvlo hvhi hζ
  have hn := fluctuationStatistic_nonneg r (v • U)
  nlinarith

end Deterministic

section Expectation

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine integrability transfer, not an inequality of totalized integrals. -/
theorem integrable_exp_cached_statistic (μ : Measure Ω) (U : Ω → E)
    (hU : Measurable U) (r ζ : E) {v L D c0 : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hζ : ‖ζ‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0)
    (hi : Integrable (fun ω => Real.exp (c0 * fluctuationStatistic r (v • U ω))) μ) :
    Integrable (fun ω => Real.exp ((c0 / 2) * fluctuationStatistic (r + v • ζ) (U ω))) μ := by
  apply (hi.const_mul (Real.exp (c0 * D))).mono'
  · have hm : Measurable (fun ω => Real.exp ((c0 / 2) *
        fluctuationStatistic (r + v • ζ) (U ω))) := by
      unfold fluctuationStatistic
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_cached_statistic_le r ζ (U ω) hvlo hvhi hζ hLD hc0

theorem integral_exp_cached_statistic_le (μ : Measure Ω) (U : Ω → E)
    (hU : Measurable U) (r ζ : E) {v L D c0 K : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hζ : ‖ζ‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0)
    (hi : Integrable (fun ω => Real.exp (c0 * fluctuationStatistic r (v • U ω))) μ)
    (hbound : (∫ ω, Real.exp (c0 * fluctuationStatistic r (v • U ω)) ∂μ) ≤ Real.exp K) :
    (∫ ω, Real.exp ((c0 / 2) * fluctuationStatistic (r + v • ζ) (U ω)) ∂μ) ≤
      Real.exp (K + c0 * D) := by
  have hi' := integrable_exp_cached_statistic μ U hU r ζ hvlo hvhi hζ hLD hc0 hi
  calc
    _ ≤ ∫ ω, Real.exp (c0 * D) * Real.exp (c0 * fluctuationStatistic r (v • U ω)) ∂μ :=
      integral_mono hi' (hi.const_mul _) (fun ω =>
        exp_cached_statistic_le r ζ (U ω) hvlo hvhi hζ hLD hc0)
    _ = Real.exp (c0 * D) * ∫ ω, Real.exp (c0 * fluctuationStatistic r (v • U ω)) ∂μ :=
      integral_const_mul _ _
    _ ≤ Real.exp (c0 * D) * Real.exp K :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp (K + c0 * D) := by rw [Real.exp_add]; ring

/-- The fixed growth coefficient becomes C0+c0, with no unnamed loss. -/
theorem integral_exp_cached_statistic_le_growth (μ : Measure Ω) (U : Ω → E)
    (hU : Measurable U) (r ζ : E) {v L D c0 C0 : ℝ}
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hζ : ‖ζ‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0)
    (hi : Integrable (fun ω => Real.exp (c0 * fluctuationStatistic r (v • U ω))) μ)
    (hbound : (∫ ω, Real.exp (c0 * fluctuationStatistic r (v • U ω)) ∂μ) ≤ Real.exp (C0 * D)) :
    (∫ ω, Real.exp ((c0 / 2) * fluctuationStatistic (r + v • ζ) (U ω)) ∂μ) ≤
      Real.exp ((C0 + c0) * D) := by
  convert integral_exp_cached_statistic_le μ U hU r ζ hvlo hvhi hζ hLD hc0 hi hbound using 1
  congr 1
  ring

end Expectation

section ActualPosterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The real channel Euler statistic uses precisely the same convention. -/
theorem fluctuationStatistic_eq_eulerTiltStatistic (r U : EuclideanSpace ℝ ι) :
    fluctuationStatistic r U = Posterior.eulerTiltStatistic r U := rfl

/-- Pointwise specialization uses the actual cache identity and actual signal scaling. -/
theorem exp_cached_baseSignal_le (s : ℝ) (z cache x : EuclideanSpace ℝ ι)
    {v L D c0 : ℝ} (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (hζ : ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0) :
    Real.exp ((c0 / 2) * fluctuationStatistic (cachedResidual z cache)
      (baseSignalFluctuation prior s z cache v x)) ≤
      Real.exp (c0 * D) * Real.exp (c0 * fluctuationStatistic
        (mixedTimeResidual prior s z cache v)
        (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x)) := by
  have hv : 0 < v := by linarith
  rw [cachedResidual_eq_mixedTime prior s z cache hv.ne',
    posteriorFluctuation_eq_smul_baseSignal prior s z cache x hv]
  exact exp_cached_statistic_le _ _ _ hvlo hvhi hζ hLD hc0

/-- Actual posterior moment transfer preserves the posterior law and proves integrability first. -/
theorem posterior_integrable_and_bound_cached_exp (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    {v L D c0 K : ℝ} (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (hζ : ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 ≤ L)
    (hLD : L ≤ D) (hc0 : 0 < c0)
    (hi : Integrable (fun x => Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s z cache v)
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x)))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)))
    (hbound : (∫ x, Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s z cache v)
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x))
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ≤ Real.exp K) :
    Integrable (fun x => Real.exp ((c0 / 2) * fluctuationStatistic (cachedResidual z cache)
      (baseSignalFluctuation prior s z cache v x)))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ∧
    (∫ x, Real.exp ((c0 / 2) * fluctuationStatistic (cachedResidual z cache)
      (baseSignalFluctuation prior s z cache v x))
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ≤ Real.exp (K + c0 * D) := by
  have hv : 0 < v := by linarith
  rw [cachedResidual_eq_mixedTime prior s z cache hv.ne']
  simp_rw [posteriorFluctuation_eq_smul_baseSignal prior s z cache _ hv] at hi hbound
  exact ⟨integrable_exp_cached_statistic _ _ (measurable_baseSignalFluctuation prior s z cache v)
    _ _ hvlo hvhi hζ hLD hc0 hi,
    integral_exp_cached_statistic_le _ _ (measurable_baseSignalFluctuation prior s z cache v)
    _ _ hvlo hvhi hζ hLD hc0 hi hbound⟩

end ActualPosterior

end SqrtDiffusion.Tests
