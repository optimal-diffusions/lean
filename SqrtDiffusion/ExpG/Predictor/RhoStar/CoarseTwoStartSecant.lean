import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Bounded complex secants along the actual spatial chord -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn

/-- The actual first-reference endpoint secant, with its exact |exp(u-s)|² scaling.
No equality with a separately based second-start continuation is asserted. -/
theorem coarseTwoStart_chord_secant
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) (hp : MemLp id 2 prior) :
    ‖channelComplexTiltMean prior s (z false)
        (coarseTwoStartChordParameter prior hJ s h z n q 1 u)-
      channelComplexTiltMean prior s (z false)
        (coarseTwoStartChordParameter prior hJ s h z n q 0 u)‖ ≤
      768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z true) n q u-
          coarsePicardComplexPoint prior hJ s h (z false) n q u‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let A := coarsePicardComplexPoint prior hJ s h (z true) n q u-
    coarsePicardComplexPoint prior hJ s h (z false) n q u
  let f' := fun lam : ℝ => (Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
    (complexCenteredSecondMoment (Channel.posterior prior s (z false))
      (channelComplexTiltDensity prior s (z false)
        (coarseTwoStartChordParameter prior hJ s h z n q lam u))
      (fun y => Real.exp s • y)) A
  have hf (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => channelComplexTiltMean prior s (z false)
        (coarseTwoStartChordParameter prior hJ s h z n q t u))
        (f' lam) (Icc (0:ℝ) 1) lam :=
    (coarseTwoStart_chord_hasDerivAt cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).hasDerivWithinAt
  have hb (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      ‖f' lam‖≤768*L*‖Complex.exp (u-(s:ℂ))‖^2*‖A‖ := by
    have hc := coarseTwoStart_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
    have ha := (norm_complexMatrixAction_le _ A).trans
      (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))
    dsimp only [f']
    rw [norm_smul,norm_pow]
    calc
      _ ≤ ‖Complex.exp (u-(s:ℂ))‖^2 * (768*L*‖A‖) :=
        mul_le_mul_of_nonneg_left ha (sq_nonneg _)
      _ = _ := by ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simpa only [sub_zero,norm_one,mul_one] using hh

include q in
/-- The separate canonical startup secant has time factor one. -/
theorem coarseTwoStart_chord_startup_secant (hp : MemLp id 2 prior) :
    ‖channelComplexTiltMean prior s (z false)
        (channelComplexRealParameter 0 (z true-z false))-
      channelComplexTiltMean prior s (z false) (channelComplexRealParameter 0 0)‖ ≤
      768*L*‖z true-z false‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let A := realEuclideanComplexification (z true-z false)
  let f' := fun lam : ℝ => complexMatrixAction
    (complexCenteredSecondMoment (Channel.posterior prior s (z false))
      (channelComplexTiltDensity prior s (z false)
        (channelComplexRealParameter 0 (lam • (z true-z false))))
      (fun y => Real.exp s • y)) A
  have hf (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => channelComplexTiltMean prior s (z false)
        (channelComplexRealParameter 0 (t • (z true-z false))))
        (f' lam) (Icc (0:ℝ) 1) lam :=
    (coarseTwoStart_chord_startup_hasDerivAt cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp).hasDerivWithinAt
  have hb (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      ‖f' lam‖≤768*L*‖z true-z false‖ := by
    have hc := coarseTwoStart_chord_startup_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
    have ha := (norm_complexMatrixAction_le _ A).trans
      (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))
    simpa only [A,realEuclideanComplexification.norm_map] using ha
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simpa only [sub_zero,norm_one,mul_one,one_smul,zero_smul] using hh

end SqrtDiffusion.RhoStar.ExpG

