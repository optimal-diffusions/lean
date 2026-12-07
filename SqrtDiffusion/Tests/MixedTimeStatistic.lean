import SqrtDiffusion.Tests.MixedTimeQueries
import SqrtDiffusion.Posterior.GaussianParity

/-! # Exact shared-cache mixed-time statistic and antithetic cancellation -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def mixedTimeTiltMean (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  Posterior.gaussianTiltMean (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v))
    a (Real.sqrt a) (-mixedTimeMeanOffset prior s z cache v) (baseSignalFluctuation prior s z cache v)

/-- Exact-score component, formed from the two actual signed query offsets. -/
def exactMixedTimeComponent (s : ℝ) (z cache : EuclideanSpace ℝ ι) (v a : ℝ)
    (g : EuclideanSpace ℝ ι) : ℝ :=
  ⟪cachedResidual z cache, (1 / 2 : ℝ) • (mixedTimeExactOffset prior s z cache v a g +
    mixedTimeExactOffset prior s z cache v a (-g))⟫ -
    v / (2 * Real.sqrt a) * ⟪g, mixedTimeExactOffset prior s z cache v a g -
      mixedTimeExactOffset prior s z cache v a (-g)⟫

/-- The offset cancels from the odd difference; all scale and trace terms are retained. -/
theorem exactMixedTimeComponent_cancellation (s : ℝ) (z cache g : EuclideanSpace ℝ ι)
    {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    exactMixedTimeComponent prior s z cache v a g -
      (⟪cachedResidual z cache, mixedTimeMeanOffset prior s z cache v⟫ -
        v * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)) =
      ⟪cachedResidual z cache, Posterior.gaussianEvenPart (mixedTimeTiltMean prior s z cache v a) g⟫ -
        v * (⟪g, Posterior.gaussianOddPart (mixedTimeTiltMean prior s z cache v a) g⟫ / Real.sqrt a -
          Matrix.trace (mixedTimeCovarianceMatrix prior s z cache v)) := by
  unfold exactMixedTimeComponent
  simp_rw [mixedTimeExactOffset_eq_gaussianTiltMean prior s z cache _ hv ha]
  unfold mixedTimeTiltMean Posterior.gaussianEvenPart Posterior.gaussianOddPart
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  ring

end SqrtDiffusion.Tests
