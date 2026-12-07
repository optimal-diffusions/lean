import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartContinuationRebase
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! The separately based actual second-start continuation equals the first-reference
spatial-chord endpoint, by exact posterior base change on the original panel ellipse. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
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
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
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
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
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
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hs := coarseTwoStart_chord_secant cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp
  rw [coarseTwoStart_chord_second_continuation_rebase cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp] at hs
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarseTwoStartChordParameter_zero_eq_own,
    ←coarseHullMean_eq_channel cρ prior J s h Cstar _ _ q (by omega) p.step_pos (by linarith) u hς] at hs
  exact hs

end SqrtDiffusion.RhoStar.ExpG

