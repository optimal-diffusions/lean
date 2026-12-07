import SqrtDiffusion.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Source-prefix pointwise density reduction for the real candidate

The unchanged earlier-good prefix supplies the Frobenius-quarter guard.
The density exponent contains an explicit finite sum of posterior trace data;
there is no assumed bound on that sum and no claim of constant domination.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

private theorem coarsePicard_pointwise_density_of_frobenius
    (n : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι)
    (h0 : 0≤u-s) (h1 : u-s≤1)
    (hD : clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z)≤1/4) :
    0 < (canonicalCoarseJacobian prior hJ s h n u z).det ∧
    Real.log (Channel.outputDensity prior s z /
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h n u z) *
        (canonicalCoarseJacobian prior hJ s h n u z).det)) ≤
      ⟪z-Channel.posteriorMean prior s z, coarsePicardPerturbation prior hJ s h n u z⟫ -
      Channel.operatorTrace (coarsePicardPerturbationDeriv prior hJ s h n u z) +
      coarseDensityRemainder prior hJ s h n u z := by
  have hpoint : channelEulerPoint prior s (u-s) z
      (coarsePicardPerturbation prior hJ s h n u z) =
        canonicalCoarsePicard prior hJ s h n u z := by
    rw [channelEulerPoint_eq_eulerMap_add, ← canonicalCoarsePicard_eq_euler_add]
  have hjac : eulerJacobian prior s (u-s) z +
      coarsePicardPerturbationDeriv prior hJ s h n u z =
        canonicalCoarseJacobian prior hJ s h n u z := by
    unfold coarsePicardPerturbationDeriv
    abel
  have hp := (outputDensity_le_perturbedEulerPoint prior s (u-s) h0 h1 z
    (coarsePicardPerturbation prior hJ s h n u z)
    (coarsePicardPerturbationDeriv prior hJ s h n u z) hD).1
  have hl := log_outputDensity_div_le_perturbedEulerPoint prior s (u-s) h0 h1 z
    (coarsePicardPerturbation prior hJ s h n u z)
    (coarsePicardPerturbationDeriv prior hJ s h n u z) hD
  rw [hjac] at hp
  rw [hjac,hpoint,add_sub_cancel] at hl
  exact ⟨hp,hl⟩

variable {H : Type*}
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The actual source prefix discharges the determinant and pointwise-density guard. -/
theorem coarseSignedDensity_prefix (hm : m≤J) (k : ℕ) (hk : k+1≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0 < (canonicalCoarseJacobian prior hJ s h (k+1) u z).det ∧
    Real.log (Channel.outputDensity prior s z /
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k+1) u z) *
        (canonicalCoarseJacobian prior hJ s h (k+1) u z).det)) ≤
      linOp (directCoarseCoeff hJ s h)
        (fun a => canonicalCoarseTraceData prior hJ s h k (directCoarseNode hJ s h a) z) u +
      coarseDensityRemainder prior hJ s h (k+1) u z := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hD := (coarseFrobenius_prefix cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm (k+1) hk u hu).2.1
  have hd := coarsePicard_pointwise_density_of_frobenius prior hJ s h (k+1) u z
    (by linarith [hu.1]) (by linarith [hu.2,p.frobenius_step_le_half]) hD
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) p.step_pos] at hd
  exact hd

end SqrtDiffusion.RhoJ.ExpG

