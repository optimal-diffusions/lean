import SqrtDiffusion.Tests.MixedTimeMoments
import SqrtDiffusion.Tests.MixedTimeStatistic
import SqrtDiffusion.Posterior.TiltConditioningFinePrecision

/-! # Actual mixed-time Gaussian precision consumers

The cached exponential moment is derived from the actual posterior moment.
All radius cutoffs and divided-tail errors are supplied by the proved T3
fine-precision consumers. Source parameter substitution is a later step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeEvenProjection (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι) : ℝ :=
  ⟪cachedResidual z cache, Posterior.gaussianEvenPart (mixedTimeTiltMean prior s z cache v a) g⟫

def mixedTimeOddTraceError (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι) : ℝ :=
  ⟪g, Posterior.gaussianOddPart (mixedTimeTiltMean prior s z cache v a) g⟫ / Real.sqrt a -
    Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)

omit [Fintype ι] in
def mixedTimeRadius (c0 C0 rate D p a : ℝ) : ℝ :=
  Posterior.conditioningChosenRadius (c0 / 2) (C0 + c0) rate D p a

omit [Fintype ι] in
def mixedTimeEvenBudget (c0 C0 rate D p a L : ℝ) : ℝ :=
  2304 * a * p * (mixedTimeRadius c0 C0 rate D p a) ^ 2 * L + Real.sqrt a * Real.exp (-rate * p)

omit [Fintype ι] in
def mixedTimeOddBudget (rate p L : ℝ) : ℝ := 256 * p * L + Real.exp (-rate * p)

section Consumers

variable (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a p c0 C0 rate D L : ℝ)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (ha : 0 < a) (hp : 2 ≤ p) (hc0 : 0 < c0)
    (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hζ : ‖mixedTimeMeanOffset prior s z cache v‖ ^ 2 ≤ L)
    (hcov : Real.sqrt (Posterior.frobeniusSq (mixedTimeCovarianceMatrix prior s z cache v)) ≤ L)
    (hexp : Integrable (fun x => Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s z cache v)
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x)))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)))
    (hbound : (∫ x, Real.exp (c0 * fluctuationStatistic
      (mixedTimeResidual prior s z cache v)
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) x))
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ≤ Real.exp (C0 * D))
    (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))

include hvlo hvhi ha hp hc0 hD hrate hK0 hL hLD hζ hcov hexp hbound hprec

/-- Both actual Gaussian parity bounds, with the cached moment premise fully discharged. -/
theorem mixedTimeParity_memLp_bound :
    (MemLp (mixedTimeEvenProjection prior s z cache v a) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (mixedTimeEvenProjection prior s z cache v a) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (mixedTimeEvenBudget c0 C0 rate D p a L)) ∧
    (MemLp (mixedTimeOddTraceError prior s z cache v a) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (mixedTimeOddTraceError prior s z cache v a) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (mixedTimeOddBudget rate p L)) := by
  let K := (C0 + c0) * D
  have hc : 0 < c0 / 2 := by linarith
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hc0.le (show 0 ≤ D by linarith)]
  have hKD : K ≤ (C0 + c0) * D := le_rfl
  have hv : 0 < v := by linarith
  have hm := posterior_integrable_and_bound_cached_exp prior s z cache hvlo hvhi hζ hLD hc0 hexp hbound
  have he : C0 * D + c0 * D = K := by dsimp [K]; ring
  rw [he] at hm
  simp_rw [fluctuationStatistic_eq_eulerTiltStatistic] at hm
  have haone := (Posterior.conditioningChosenRadius_numerical_control
    (c := c0 / 2) (C₀ := C0 + c0) (rate := rate) hc hD hp ha hK hKD hprec).1
  have hLR : L ≤ (mixedTimeRadius c0 C0 rate D p a) ^ 2 :=
    hLD.trans (Posterior.conditioningChosenRadius_sq_ge_dimension hc
      (by linarith) (by linarith) ha haone)
  have hβ : ‖-mixedTimeMeanOffset prior s z cache v‖ ^ 2 ≤ L := by simpa only [norm_neg] using hζ
  have hcenter := integral_baseSignalFluctuation prior s z cache hv
  have hU := measurable_baseSignalFluctuation prior s z cache v
  have hcov' : Real.sqrt (Posterior.frobeniusSq
      (Posterior.secondMomentMatrix (μ := Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))
        (baseSignalFluctuation prior s z cache v))) ≤ L := hcov
  have hEven := Posterior.gaussianTiltMean_conditioning_fine_even_projection
    a p (c0 / 2) K (C0 + c0) rate D ha hp hc hrate hD hK hKD
    (-mixedTimeMeanOffset prior s z cache v) (cachedResidual z cache)
    (baseSignalFluctuation prior s z cache v) hU hm.1 hm.2 hcenter hprec L hL hLR hβ hcov'
  have hOdd := Posterior.gaussianTiltMean_conditioning_fine_odd_trace
    a p (c0 / 2) K (C0 + c0) rate D ha hp hc hrate hD hK hKD
    (-mixedTimeMeanOffset prior s z cache v) (cachedResidual z cache)
    (baseSignalFluctuation prior s z cache v) hU hm.1 hm.2 hcenter hprec L hL hLR hβ hcov'
  exact ⟨hEven, hOdd⟩

/-- Error bound for the actual source component, derived from actual antithetic query data. -/
theorem mixedTimeComponent_memLp_bound :
    MemLp (fun g => exactMixedTimeComponent prior s z cache v a g -
      (⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache v⟫ -
        v * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)))
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => exactMixedTimeComponent prior s z cache v a g -
      (⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache v⟫ -
        v * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)))
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (mixedTimeEvenBudget c0 C0 rate D p a L + v * mixedTimeOddBudget rate p L) := by
  obtain ⟨he, ho⟩ := mixedTimeParity_memLp_bound prior s z cache v a p c0 C0 rate D L
    hvlo hvhi ha hp hc0 hD hrate hK0 hL hLD hζ hcov hexp hbound hprec
  have hv : 0 < v := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  have heq : (fun g => exactMixedTimeComponent prior s z cache v a g -
      (⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache v⟫ -
        v * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v))) =
      fun g => mixedTimeEvenProjection prior s z cache v a g - v * mixedTimeOddTraceError prior s z cache v a g :=
    funext (fun g => exactMixedTimeComponent_cancellation prior s z cache g hv ha)
  rw [heq]
  refine ⟨he.1.sub (ho.1.const_mul v), ?_⟩
  calc
    _ ≤ eLpNorm (mixedTimeEvenProjection prior s z cache v a) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
      eLpNorm (fun g => v * mixedTimeOddTraceError prior s z cache v a g) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) := eLpNorm_sub_le hp1
    _ ≤ ENNReal.ofReal (mixedTimeEvenBudget c0 C0 rate D p a L) +
      ENNReal.ofReal v * ENNReal.ofReal (mixedTimeOddBudget rate p L) := by
      apply add_le_add he.2
      change eLpNorm (v • mixedTimeOddTraceError prior s z cache v a) _ _ ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hv.le]
      exact mul_le_mul' le_rfl ho.2
    _ = _ := by
      rw [← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_add]
      · unfold mixedTimeEvenBudget
        positivity
      · unfold mixedTimeOddBudget
        positivity

end Consumers

end SqrtDiffusion.Tests
