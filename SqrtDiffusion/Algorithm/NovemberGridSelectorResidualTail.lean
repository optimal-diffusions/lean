import SqrtDiffusion.Algorithm.NovemberGridSelectorVisitTail
import SqrtDiffusion.Tests.CovarianceProbePrecision

/-! Lift one-sided analytic probe errors to the Gaussian bank without a
multiplicative probe-count penalty. No independence among the errors is used
in the final RMS aggregation apart from the bank's coordinate marginals. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem oneSidedResidual_bankTail {q : ℕ} (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior] (s a : ℝ)
    (z cache : E) {p B r : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B) (hr : 0 < r)
    (hm : MemLp (normalizedCovarianceProbeError prior s a z cache)
       (ENNReal.ofReal p) (stdGaussian E))
    (hLp : eLpNorm (normalizedCovarianceProbeError prior s a z cache)
       (ENNReal.ofReal p) (stdGaussian E) ≤ ENNReal.ofReal B) :
    probeLaw (ι := ι) q {g | r < rootMeanSquare q
      (fun j (gs : Fin q → E) => normalizedCovarianceProbeError prior s a z cache (gs j)) g} ≤
      ENNReal.ofReal ((B/r)^p) := by
  let f : Fin q → (Fin q → E) → E := fun j g =>
    normalizedCovarianceProbeError prior s a z cache (g j)
  have hmp (j : Fin q) := measurePreserving_eval (fun _ : Fin q => stdGaussian E) j
  have hf (j : Fin q) : MemLp (f j) (ENNReal.ofReal p) (probeLaw q) :=
    hm.comp_measurePreserving (hmp j)
  have hbound (j : Fin q) : eLpNorm (f j) (ENNReal.ofReal p) (probeLaw q) ≤ ENNReal.ofReal B :=
    (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (hmp j)).trans_le hLp
  exact rootMeanSquare_tail_bound_uniform (probeLaw q) q hq p B r hp hB hr f hf hbound

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
