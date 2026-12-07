import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordAffine
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual spatial-chord derivatives from original two endpoint histories -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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
  have hid := coarseTwoStart_chord_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hcov := coarseTwoStart_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hexp := coarseTwoStart_chord_weighted_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z false)
    (coarseTwoStartResidual prior s z lam)
    (coarseTwoStartChordParameter prior hJ s h z n q lam u)
    (coarsePicardComplexPoint prior hJ s h (z true) n q u-
      coarsePicardComplexPoint prior hJ s h (z false) n q u)
    (by norm_num : (0:ℝ)<1/320) hid.raw_partition_ne_zero hcov hexp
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
  have hid := coarseTwoStart_chord_startup_identification cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hcov := coarseTwoStart_chord_startup_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hexp := coarseTwoStart_chord_startup_weighted_exp_moment cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z false)
    (coarseTwoStartResidual prior s z lam)
    (channelComplexRealParameter 0 (lam • (z true-z false)))
    (realEuclideanComplexification (z true-z false))
    (by norm_num : (0:ℝ)<1/160) hid.raw_partition_ne_zero hcov hexp
  simp only [channelComplexRealParameter,Complex.ofReal_zero,Complex.exp_zero,one_pow,one_smul] at hd
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoStartStartupParameter_affine z lam t]
    rfl

end SqrtDiffusion.RhoStar
