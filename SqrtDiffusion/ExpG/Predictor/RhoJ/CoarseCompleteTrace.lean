import SqrtDiffusion.Predictor.RhoJ.CoarseCompleteTrace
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

/-! # Source-budgeted complete real nodal signed trace and next-update transport

The old certified row supplies the absolute nodal data. Actual finite signed
integration then gives the next correction, without positivity of interpolation
weights or an extra posterior certificate. Density remainders remain separate.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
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

/-- Every term of the actual real trace identity is paid from the original source scale. -/
theorem coarseCompleteTrace_nodal (hm : m≤J) (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    |canonicalCoarseTraceData prior hJ s h n (directCoarseNode hJ s h ij) z|≤
      13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  classical
  let t := directCoarseNode hJ s h ij
  let v := Real.exp (t-s)
  let ζ := canonicalCoarseField prior hJ s h n t z
  let Δ := coarsePicardPerturbation prior hJ s h n t z
  let A := v/(v-1)*(jeffreysDiv (Channel.posterior prior s z)
    (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal
  let V := (v+1)/(2*v)*‖ζ‖^2-v/(v-1)*⟪Δ,ζ⟫
  let S := -(v-1)/(2*v)*(Channel.operatorTrace (Channel.posteriorCovariance prior t
    (canonicalCoarsePicard prior hJ s h n t z))+v^2*Channel.operatorTrace (Channel.posteriorCovariance prior s z))
  let K := Channel.operatorTrace ((Channel.posteriorCovariance prior t
    (canonicalCoarsePicard prior hJ s h n t z)).comp
      (canonicalCoarseJacobian prior hJ s h n t z-ContinuousLinearMap.id ℝ _))
  let R := interpolationRemainderConstant 2*coarseTrajectoryQ J b/h
  have ht : t∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  have hτh : t-s≤h := by have he := (directCoarseNode_mem hJ s p.step_pos ij).2; linarith
  have hA : |A|≤10*R := by
    have ha := (coarseTrajectory_prefix_jeffreys_trace cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm n hn ij.1 ht).2
    convert ha using 1; dsimp [R]; ring
  have hV : |V|≤R :=
    (coarseVectorTrace_nodal cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn ij).2.2.2.trans p.signedTrace_vector_budget
  have hS : |S|≤R := by
    have hs := (coarseScalarTrace_panel cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn ij.1 ht).2
    refine hs.trans (le_trans ?_ p.signedTrace_scalar_covariance_budget)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτh (by positivity)) p.Dbar_nonneg
  have hK : |K|≤R :=
    (coarseCovarianceTrace_node_le_step cρ prior hprior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn ij).trans p.signedTrace_covariance_jacobian_budget
  have he : canonicalCoarseTraceData prior hJ s h n t z=A+V+S-K := by
    dsimp [canonicalCoarseTraceData,A,V,S,K,v,ζ,Δ]
    ring
  change |canonicalCoarseTraceData prior hJ s h n t z|≤_
  rw [he]
  calc
    _ ≤ |A+V+S|+|K| := abs_sub _ _
    _ ≤ (|A+V|+|S|)+|K| := add_le_add (abs_add_le (A+V) S) le_rfl
    _ ≤ ((|A|+|V|)+|S|)+|K| := add_le_add (add_le_add (abs_add_le A V) le_rfl) le_rfl
    _ ≤ ((10*R+R)+R)+R := add_le_add (add_le_add (add_le_add hA hV) hS) hK
    _ = _ := by dsimp [R]; ring

/-- Finite signed integration transports the old-row bound to the next correction. -/
theorem coarseCompleteTrace_next (hm : m≤J) (n : Fin J) (hn : n.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    |⟪z-Channel.posteriorMean prior s z,coarsePicardPerturbation prior hJ s h (n.val+1) u z⟫-
      Channel.operatorTrace (coarsePicardPerturbationDeriv prior hJ s h (n.val+1) u z)|≤
      lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h hp p.step_pos]
  rw [← Real.norm_eq_abs,← directCoarseOp_eq_linOp]
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hR : 0≤13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h := by
    have hC2 := one_le_interpolationRemainderConstant_two
    have hQ := p.Q_pos
    have hh := p.step_pos
    positivity
  change ‖directCoarseNodalIntegral hJ s h
    (fun i j => canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) z) u‖≤_
  have hv (i j : Fin (N+1)) :
      ‖canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) z‖≤
        13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h := by
    simpa only [Real.norm_eq_abs] using
      coarseCompleteTrace_nodal cρ prior hprior hJ s h Cstar eps L b d1 z m hg
        p h3 hC heps hepsL hm n.val hn (i,j)
  simpa only [Nat.add_sub_cancel] using directCoarse_nodal_bound_log (E := ℝ) (by omega : 0<N) s p.step_pos
    (fun i j => canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) z)
    (13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h) hR hv u hu

end SqrtDiffusion.RhoJ.ExpG

