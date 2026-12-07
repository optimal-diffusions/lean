import SqrtDiffusion.Predictor.RhoJ.CoarseDensityRemainder
import SqrtDiffusion.ExpG.Parameters.CoarseThetaBudgets
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseJeffreysBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCompleteTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseVectorTrace
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual quadratic density remainder under the original good prefix

The four physical terms retain the causal square before source margins pay them.
Finite prior moment supplies genuine differentiation, while the effective base
trace comes from the normalized posterior exponential moment.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- Genuine physical covariance, displacement and derivative control retains (u−s)². -/
theorem coarseDensityRemainder_time (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0≤coarseDensityRemainder prior hJ s h n u z ∧
    coarseDensityRemainder prior hJ s h n u z≤
      4*(u-s)^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
        (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
        ((10/3)*lebesgueLog (J-1)*(7584*L))^2) := by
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
  have hdisp : ‖coarsePicardPerturbation prior hJ s h n u z‖≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(u-s) :=
    coarseInjectivity_causal_displacement cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n (hn.trans (min_le_left _ _)) hu
  have hd := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
  have hj := (coarseTimePerturbationJacobian_prefix cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn u hu).2
  have hj' := (Real.sqrt_le_iff).1 hj |>.2
  refine ⟨coarseDensityRemainder_nonneg prior hJ s h n u z,?_⟩
  unfold coarseDensityRemainder
  rw [trace_channelCovMat]
  calc
    _ ≤ 4*((u-s)^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar)+
        (u-s)^2*(7584*L)^2+
        (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(u-s))^2+
        ((10/3)*lebesgueLog (J-1)*(u-s)*(7584*L))^2) := by gcongr
    _ = _ := by ring

/-- All four actual quadratic terms are paid without strengthening the source scale. -/
theorem coarseDensityRemainder_le_one (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    coarseDensityRemainder prior hJ s h n u z≤1 :=
  (coarseDensityRemainder_time cρ prior hprior hJ s h Cstar eps L b d1 z m hg
    p h3 hC heps hepsL hm n hn u hu).2.trans
    (p.densityRemainder_time_budget (by linarith) (by linarith [hu.1]) (by linarith [hu.2]))

end SqrtDiffusion.RhoJ.ExpG

