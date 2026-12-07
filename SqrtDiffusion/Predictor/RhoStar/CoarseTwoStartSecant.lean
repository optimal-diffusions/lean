import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
import Mathlib.Analysis.Calculus.MeanValue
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
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordMoments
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Bounded complex secants along the actual spatial chord -/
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

end SqrtDiffusion.RhoStar
