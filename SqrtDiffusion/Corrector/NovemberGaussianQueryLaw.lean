import SqrtDiffusion.Corrector.NovemberAffineReference
import SqrtDiffusion.Corrector.NovemberReferenceQuery

/-! The actual affine Gaussian reference marginal is a Gaussian observation
of the lagged causal predictor point, without any score query law premise. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion.Brownian
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {h η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η)

theorem affineReference_query_marginal
    (mean : VectorPath 0 h ι) (t : Icc 0 h) (z cache disp : E)
    (hMean : mean t = gaussianReferenceMean η t.val z cache disp) :
    let v := lag η t.val
    let x := z + (Real.exp v-1) • cache + disp
    ((Measure.dirac ()).prod (vectorPathLaw hh ι)).map
      (fun w => affineReference hh hη mean w t) =
      (stdGaussian E).map (fun g => estimateQuery
        (referenceTilt η t.val) x (Real.exp v • cache) g) := by
  dsimp only
  rw [affineReference_marginal hh hη mean t]
  congr 1
  funext g
  rw [hMean]
  exact referenceGaussian_eq_query η t.val hη t.2.1 z cache disp g

end SqrtDiffusion.Corrector.November
