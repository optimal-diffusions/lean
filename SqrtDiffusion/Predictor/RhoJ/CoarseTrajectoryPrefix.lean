import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Algorithm.Execution.CoarseCertificateCanonical
import SqrtDiffusion.Algorithm.Execution.CoarseJointSoundness
import SqrtDiffusion.Tests.PosteriorCertificatePropagation
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual accepted jointly good prefix supplies the starting Euler certificates -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem hullAuxPoint_zero (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (a : HullIndex J) :
    hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (fun _ _ => 0) a =
      coarseTrajectoryEuler prior s h z := by
  simp [hullAuxPoint, coarseTrajectoryEuler, Tests.cachedEulerPoint]

end SqrtDiffusion.RhoJ
