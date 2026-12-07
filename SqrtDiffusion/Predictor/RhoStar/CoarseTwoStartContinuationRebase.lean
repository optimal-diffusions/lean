import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.Posterior.ChannelComplexBaseChange
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! The separately based actual second-start continuation equals the first-reference
spatial-chord endpoint, by exact posterior base change on the original panel ellipse. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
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
variable (n : ℕ) (hn : n≤m) (q : Fin J) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hu

/-- Exact actual-channel endpoint identity under only the accepted original hypotheses. -/
theorem coarseTwoStart_chord_second_channel_rebase (hp : MemLp id 2 prior) :
    channelComplexTiltMean prior s (z false)
      (coarseTwoStartChordParameter prior hJ s h z n q 1 u) =
    channelComplexTiltMean prior s (z true)
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (z true) n) u) := by
  have hid := coarseTwoStart_chord_identification cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q 1 (by norm_num) u hu hp
  have hcov := coarseTwoStart_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q 1 (by norm_num) u hu hp
  have hz := hid.raw_partition_ne_zero
  have hi := hid.raw_integrable
  have hy := hcov.integrable_complexified_signal
  rw [coarseTwoStartChordParameter_one_eq_pointParameter] at hz hi hy ⊢
  have he := channelComplexTiltMean_rebase prior s (z false) (z true)
    (u-(s:ℂ)) (coarsePicardComplexPoint prior hJ s h (z true) n q u) hz hi hy
  rw [channelComplexPointParameter_coarsePicardComplexPoint] at he
  exact he

/-- The endpoint is the existing separately based second-start panel continuation. -/
theorem coarseTwoStart_chord_second_continuation_rebase (hp : MemLp id 2 prior) :
    channelComplexTiltMean prior s (z false)
      (coarseTwoStartChordParameter prior hJ s h z n q 1 u) =
    coarseHullMean cρ prior J s h Cstar (z true)
      (coarsePriorCoefficient prior hJ s h (z true) n) q u := by
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarseHullMean_eq_channel cρ prior J s h Cstar _ _ q (by omega) p.step_pos (by linarith) u hς]
  exact coarseTwoStart_chord_second_channel_rebase cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp

/-- The accepted 768 L secant now compares the two separately based existing continuations. -/
theorem coarseTwoStart_separate_continuation_secant (hp : MemLp id 2 prior) :
    ‖coarseHullMean cρ prior J s h Cstar (z true)
        (coarsePriorCoefficient prior hJ s h (z true) n) q u-
      coarseHullMean cρ prior J s h Cstar (z false)
        (coarsePriorCoefficient prior hJ s h (z false) n) q u‖ ≤
      768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z true) n q u-
          coarsePicardComplexPoint prior hJ s h (z false) n q u‖ := by
  have hs := coarseTwoStart_chord_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp
  rw [coarseTwoStart_chord_second_continuation_rebase cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp] at hs
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarseTwoStartChordParameter_zero_eq_own,
    ←coarseHullMean_eq_channel cρ prior J s h Cstar _ _ q (by omega) p.step_pos (by linarith) u hς] at hs
  exact hs

end SqrtDiffusion.RhoStar
