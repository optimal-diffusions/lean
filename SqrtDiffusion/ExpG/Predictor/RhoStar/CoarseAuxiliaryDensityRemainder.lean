import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.ExpG.Parameters.CoarseThetaBudgets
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
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! The four physical auxiliary density terms at the actual look-ahead time 3h.
The fixed-ellipse derivative coefficient bound and original auxiliary displacement are
used directly; this is not an out-of-interval application of the real candidate remainder. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The original analytic coefficient estimate pays a quarter-norm derivative, not an assumed bound. -/
theorem coarseAuxiliaryDensity_derivative_small (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) :
    Real.sqrt (clmFrobeniusSq (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z))≤1/4 ∧
    clmFrobeniusSq (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z)≤1/16 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hcoef := coarseAuxiliaryCoefficientDerivative_prefix cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0 hk0 a.1.1 a.1.2
  have hscale : ‖hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^a.1.2.val)‖=
      Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^a.1.2.val := by
    cases a.2 <;> simp [hullAuxSign,Real.norm_eq_abs,
      abs_of_nonneg p.auxiliary_nonneg,abs_of_pos p.step_pos,abs_of_pos (rhoJ_pos cρ J)]
  have hquarter : Real.sqrt (clmFrobeniusSq
      (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z))≤1/4 := by
    rw [←norm_clmComplexEuclidean,coarseAuxPerturbationDeriv_eq_coefficient,map_smul,
      norm_smul,hscale,norm_clmComplexEuclidean]
    calc
      _ = (Cstar*h*(J:ℝ)^2)*((rhoJ cρ J)^a.1.2.val*Real.sqrt
          (clmFrobeniusSq (coarsePotentialCoefficientDeriv prior hJ s h k0 z a.1.1 a.1.2))) := by ring
      _ ≤ (Cstar*h*(J:ℝ)^2)*(1080000*L) := mul_le_mul_of_nonneg_left hcoef (by
        have := p.auxiliary_nonneg; have := p.step_pos; positivity)
      _ ≤ 1/4 := by convert p.auxiliaryDensity_derivative_margin using 1; ring
  have hs := Real.sq_sqrt (show 0≤clmFrobeniusSq
    (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z) from frobeniusSq_nonneg _)
  have hn := Real.sqrt_nonneg (clmFrobeniusSq (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z))
  exact ⟨hquarter,by nlinarith⟩

/-- Each of the four actual physical terms fits one sixteenth, at time 3h itself. -/
theorem coarseAuxiliaryDensity_terms (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    (3*h)^2*Matrix.trace (channelCovMat prior s z)≤1/16 ∧
    (3*h)^2*frobeniusSq (channelCovMat prior s z)≤1/16 ∧
    ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z‖^2≤1/16 ∧
    clmFrobeniusSq (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k0,a) z)≤1/16 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let q : Fin J := ⟨0,by omega⟩
  have ht : directCoarseNode hJ s h (q,q)∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)).le q
  have htrace := (coarseScalarTrace_traces cρ prior hJ s h Cstar eps L b d1 z m hg
    p h3 hC heps hepsL hm 0 (Nat.zero_le _) q ht).1.2
  have hcov := (coarseFrobenius_start_covariance cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 heps hepsL).2
  rw [clmFrobeniusSq_posteriorCovariance] at hcov
  have hc := (Real.sqrt_le_iff).1 hcov |>.2
  have hd := coarseAuxPerturbation_prefix_norm cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0 hk0 a
  have hds := pow_le_pow_left₀ (norm_nonneg _) hd 2
  refine ⟨?_,?_,hds.trans p.auxiliaryDensity_displacement_budget,
    (coarseAuxiliaryDensity_derivative_small cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm k0 hk0 a).2⟩
  · rw [trace_channelCovMat]
    exact (mul_le_mul_of_nonneg_left htrace (sq_nonneg _)).trans p.auxiliaryDensity_start_trace_budget
  · exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans p.auxiliaryDensity_covariance_budget

end SqrtDiffusion.RhoStar.ExpG

