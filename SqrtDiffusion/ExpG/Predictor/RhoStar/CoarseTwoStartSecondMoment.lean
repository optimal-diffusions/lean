import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine second moments of the actual family about its first starting center -/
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

/-- Every actual combined member has an integrable common-center second moment ≤24L. -/
theorem coarseTwoStart_common_second_moment (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    (∀ j k, Integrable (fun y =>
      Channel.posteriorFluctuation prior s (z false) y j *
      Channel.posteriorFluctuation prior s (z false) y k)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)) ∧
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (Channel.posteriorFluctuation prior s (z false))))≤24*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n i
  have hU : MemLp (Channel.posteriorFluctuation prior s (z false)) 2
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_posteriorFluctuation_posterior (prior := prior) s (z false) _ _
  refine ⟨integrable_real_coordinate_products _ hU,?_⟩
  have hY : MemLp (fun y => Real.exp s • y) 2
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_signal_posterior prior s _ _
  have hc := coarseHullVertex_signal_covariance cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hm' := coarseTwoStart_pair_mean cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i (false,none)
  change ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)-
    (∫ y, Real.exp s • y ∂Channel.posterior prior s (z false))‖≤Real.sqrt (12*L) at hm'
  rw [←Channel.posteriorMean_eq_integral] at hm'
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm' 2
  rw [Real.sq_sqrt (by have := p.tolerance_pos; positivity : 0≤12*L)] at hs
  have hb := sqrt_density_reference_secondMoment_le_covariance_add_mean_sq
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)
    hd.2.2.2.2 hd.1 (fun y => (hd.2.2.1 y).le) hd.2.1 hd.2.2.2.1
    (fun y => Real.exp s • y) (measurable_signal s) hY (Channel.posteriorMean prior s (z false))
  have he := realWeightedSecondMoment_eq_secondMomentMatrix
    (μ := Channel.posterior prior s (z false))
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)
    (Channel.posteriorFluctuation prior s (z false)) hd.1
    (Filter.Eventually.of_forall fun y => (hd.2.2.1 y).le)
  have hlaw : positiveWeightMeasure (Channel.posterior prior s (z false))
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n i)=
      coarseTwoStartLaw cρ prior hJ s h Cstar z n i := hd.2.2.2.2.symm
  rw [hlaw] at he
  change Real.sqrt (frobeniusSq (realWeightedSecondMoment _ _
    (Channel.posteriorFluctuation prior s (z false))))≤_ at hb
  rw [he] at hb
  change Real.sqrt (frobeniusSq (realCenteredSecondMoment
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (fun y => Real.exp s • y)))≤12*L at hc
  exact hb.trans (by linarith)

end SqrtDiffusion.RhoStar.ExpG

