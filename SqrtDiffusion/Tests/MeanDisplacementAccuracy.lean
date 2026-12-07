import SqrtDiffusion.Tests.MeanDisplacement
import SqrtDiffusion.Tests.TolerantDecision

/-! # Mean displacement decisions from original coarse posterior conditions

The Gaussian exception is the original coarse estimate exception. Prescribed
raw errors remain pointwise conditions until retained-history transfer is
instantiated. The same computed cache appears in both target and statistic.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual proved coarse returned-error budget at the Euler look-ahead point. -/
def meanDisplacementErrorBudget (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z cache : E) (v a p c R κTail δ1 : ℝ) : ℝ :=
  κTail * Oracle.likelihoodErrorScale prior (s + Real.log v) a p c R (cachedEulerPoint z cache v) +
    (Oracle.queryScale a)⁻¹ * δ1

/-- Actual original two-noise Gaussian exception, with the computed anchor retained. -/
def meanDisplacementGaussianException (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s : ℝ) (z cache : E) (v a p c D R κTail : ℝ) : Set (E × E) :=
  Oracle.coarseOracleException prior field (s + Real.log v) a p c D R κTail (cachedEulerPoint z cache v)

/-- Original moment/precision/anchor guards give the Gaussian mass and both conditional decisions. -/
theorem meanDisplacement_gaussian_guarantee (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hfield : Measurable (Function.uncurry field))
    (s : ℝ) (z cache : E) (v a p c K D R κTail δ0 δ1 κTest L : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hDlower : 2 * K / c ≤ D) (hTail : 1 < κTail) (hsmall : a * p * D ≤ 1 / 32) (hR : 0 ≤ R)
    (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hradius : κTail * Oracle.anchorErrorScale a p D ≤ R / 4)
    (hδ0 : Oracle.queryScale a * δ0 ≤ R / 4) (_hTest : 0 < κTest) (_hL : 0 < L)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (cachedEulerPoint z cache v - Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v))
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) y)))
      (Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)))
    (hbound : (∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (cachedEulerPoint z cache v - Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v))
      (Channel.posteriorFluctuation prior (s + Real.log v) (cachedEulerPoint z cache v) y))
      ∂Channel.posterior prior (s + Real.log v) (cachedEulerPoint z cache v)) ≤ Real.exp K)
    (hmargin : v⁻¹ * meanDisplacementErrorBudget prior s z cache v a p c R κTail δ1 ≤ κTest * Real.sqrt L / 2) :
    MeasurableSet (meanDisplacementGaussianException prior field s z cache v a p c D R κTail) ∧
    Oracle.freshGaussianLaw (meanDisplacementGaussianException prior field s z cache v a p c D R κTail) ≤
      2 * ENNReal.ofReal κTail ^ (-p) ∧
    ∀ g : E × E, g ∉ meanDisplacementGaussianException prior field s z cache v a p c D R κTail →
      Oracle.anchorScoreError prior field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 ≤ δ0 →
      Oracle.estimateScoreError prior field (s + Real.log v) a (cachedEulerPoint z cache v) g.1 g.2 ≤ δ1 →
      |meanDisplacementStatistic field s z cache v a g - meanDisplacementTarget prior s z cache v| ≤
        v⁻¹ * meanDisplacementErrorBudget prior s z cache v a p c R κTail δ1 ∧
      (meanDisplacementStatistic field s z cache v a g ≤ κTest * Real.sqrt L →
        meanDisplacementTarget prior s z cache v ≤ 3 * κTest * Real.sqrt L / 2) ∧
      (meanDisplacementTarget prior s z cache v ≤ κTest * Real.sqrt L / 2 →
        meanDisplacementStatistic field s z cache v a g ≤ κTest * Real.sqrt L) := by
  obtain ⟨hMeas, hMass, hAccuracy⟩ := Oracle.coarse_prescribed_estimate_accuracy prior
    (s + Real.log v) a p c K D R κTail δ0 δ1 ha hp hc hK1 hDlower hTail hsmall hR
    hlikelihood hcut hradius hδ0 (cachedEulerPoint z cache v) field hfield hexp hbound
  refine ⟨hMeas, hMass, ?_⟩
  intro g hgood h0 h1
  have hEst := (hAccuracy g hgood h0 h1).2
  have hStat := (meanDisplacementStatistic_error_le prior field s z cache v a hv g).trans
    (mul_le_mul_of_nonneg_left hEst (inv_nonneg.mpr hv.le))
  have hDecision := soundness_completeness_of_error
    (meanDisplacementStatistic field s z cache v a g) (meanDisplacementTarget prior s z cache v)
    κTest (Real.sqrt L) (κTest / 2) (3 * κTest / 2) (κTest * Real.sqrt L / 2)
    (hStat.trans hmargin) (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
  refine ⟨hStat, ?_, ?_⟩
  · intro h
    have hh := hDecision.1 h
    convert hh using 1
    ring
  · intro h
    apply hDecision.2
    convert h using 1
    ring

end SqrtDiffusion.Tests
