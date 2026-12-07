import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Algorithm.Execution.CoarseCertificateCanonical
import SqrtDiffusion.Algorithm.Execution.CoarseJointSoundness
import SqrtDiffusion.Tests.PosteriorCertificatePropagation
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual accepted jointly good prefix supplies the starting Euler certificates -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem hullAuxPoint_zero (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (a : HullIndex J) :
    hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (fun _ _ => 0) a =
      coarseTrajectoryEuler prior s h z := by
  simp [hullAuxPoint, coarseTrajectoryEuler, Tests.cachedEulerPoint]

end SqrtDiffusion.RhoStar
