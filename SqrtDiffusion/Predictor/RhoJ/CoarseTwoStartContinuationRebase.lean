import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecantReal
import SqrtDiffusion.Posterior.ChannelComplexBaseChange
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! The separately based actual second-start continuation equals the first-reference
spatial-chord endpoint, by exact posterior base change on the original panel ellipse. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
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

end SqrtDiffusion.RhoJ
