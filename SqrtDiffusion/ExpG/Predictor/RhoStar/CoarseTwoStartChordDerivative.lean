import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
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

/-! # Actual spatial-chord derivatives from original two endpoint histories -/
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
include hn hlam

/-- The genuine actual chord derivative, derived from weighted differentiation at every
point of the segment. No intermediate good-history assumption is introduced. -/
theorem coarseTwoStart_chord_hasDerivAt
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) (hp : MemLp id 2 prior) :
    HasDerivAt (fun t : ℝ => channelComplexTiltMean prior s (z false)
      (coarseTwoStartChordParameter prior hJ s h z n q t u))
      ((Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s (z false))
          (channelComplexTiltDensity prior s (z false)
            (coarseTwoStartChordParameter prior hJ s h z n q lam u))
          (fun y => Real.exp s • y))
        (coarsePicardComplexPoint prior hJ s h (z true) n q u-
          coarsePicardComplexPoint prior hJ s h (z false) n q u)) lam := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hid := coarseTwoStart_chord_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hcov := coarseTwoStart_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hexp := coarseTwoStart_chord_weighted_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z false)
    (coarseTwoStartResidual prior s z lam)
    (coarseTwoStartChordParameter prior hJ s h z n q lam u)
    (coarsePicardComplexPoint prior hJ s h (z true) n q u-
      coarsePicardComplexPoint prior hJ s h (z false) n q u)
    (by positivity : (0:ℝ)<(ϑ/10)) hid.raw_partition_ne_zero hcov hexp
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoStartChordParameter_affine prior hJ s h z n q lam t u]

include q in
/-- Separate startup derivative: this is the canonical starting chord, not a panel extension. -/
theorem coarseTwoStart_chord_startup_hasDerivAt (hp : MemLp id 2 prior) :
    HasDerivAt (fun t : ℝ => channelComplexTiltMean prior s (z false)
      (channelComplexRealParameter 0 (t • (z true-z false))))
      (complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s (z false))
          (channelComplexTiltDensity prior s (z false)
            (channelComplexRealParameter 0 (lam • (z true-z false))))
          (fun y => Real.exp s • y))
        (realEuclideanComplexification (z true-z false))) lam := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hid := coarseTwoStart_chord_startup_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hcov := coarseTwoStart_chord_startup_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hexp := coarseTwoStart_chord_startup_weighted_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z false)
    (coarseTwoStartResidual prior s z lam)
    (channelComplexRealParameter 0 (lam • (z true-z false)))
    (realEuclideanComplexification (z true-z false))
    (by positivity : (0:ℝ)<(ϑ/5)) hid.raw_partition_ne_zero hcov hexp
  simp only [channelComplexRealParameter,Complex.ofReal_zero,Complex.exp_zero,one_pow,one_smul] at hd
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoStartStartupParameter_affine z lam t]
    rfl

end SqrtDiffusion.RhoStar.ExpG

