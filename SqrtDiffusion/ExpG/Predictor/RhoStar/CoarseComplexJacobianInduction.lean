import SqrtDiffusion.Predictor.RhoStar.CoarseComplexJacobianInduction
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The literal good prefix pays the all-old-row complex Jacobian induction
G_m supplies F_k only for k<=m; those fields supply A_k through k=m+1. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Uniform filled-ellipse deviation, including the next untested mathematical Jacobian. -/
theorem coarseJacobianComplex_prefix_bound (hm : m≤J) :
    ∀ k : ℕ, k≤m+1 → ∀ q : Fin J, ∀ u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J),
      ‖coarseJacobianComplex prior hJ s h z k q u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤10000000*(J:ℝ)*h*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hfamilies := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm
  have hcs : ‖clmComplexEuclidean (Channel.posteriorCovariance prior s z)‖≤12*L := by
    rw [norm_clmComplexEuclidean,clmFrobeniusSq_posteriorCovariance]
    exact (hfamilies 0 (Nat.zero_le _)).cov_start
  have hL := p.tolerance_pos
  have hh := p.step_pos
  have hj := p.J_real
  have hE (q : Fin J) (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
      ‖coarseEulerJacobianComplex prior s z u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤36*h*L := by
    obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
    have hv1 : ‖Complex.exp (u-(s:ℂ))-1‖≤3*h :=
      (Complex.norm_exp_sub_one_le (by linarith [Real.log_two_lt_d9])).trans (by linarith)
    unfold coarseEulerJacobianComplex
    rw [add_sub_cancel_left,norm_smul]
    exact (mul_le_mul hv1 hcs (norm_nonneg _) (by positivity)).trans_eq (by ring)
  intro k
  induction k with
  | zero =>
    intro _ q u hu
    exact (hE q u hu).trans (by nlinarith [mul_pos hh hL])
  | succ k ih =>
    intro hk q u hu
    have hA (j : Fin J) (v : ℂ) (hv : v∈panelEllipse (directCoarseEndpoint J s h j.castSucc)
        (directCoarseEndpoint J s h j.succ) (rhoJ cρ J)) :
        ‖coarseJacobianComplex prior hJ s h z k j v-
          clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1 :=
      (ih (by omega) j v hv).trans p.complexJacobian_margin
    have hf (j : Fin J) : AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
        (directCoarseEndpoint J s h j.succ) (rhoJ cρ J) (20000*L)
        (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k j) :=
      analyticOnBernsteinEllipse_coarseFieldDerivativeComplex cρ prior hJ s h Cstar z
        b d1 L p h3 hC k (hfamilies k (by omega)) j (hA j)
    have hnode (j r : Fin J) : coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k j
        (lobattoNode J hJ (directCoarseEndpoint J s h j.castSucc)
          (directCoarseEndpoint J s h j.succ) r : ℂ)=
        coarseDerivativeSamples prior hJ s h z k j r := by
      have ht := lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh j)).le r
      have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh j))
        (rhoJ_ge_one cρ J) ht
      have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
        (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) j he
      exact coarseFieldDerivativeComplex_real cρ prior hJ s h Cstar z hh (by linarith) k j ht hς
    have hi := norm_coarseNodalIntegralC_le_of_panel_analytic cρ hJ s hh
      (coarseDerivativeSamples prior hJ s h z k)
      (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k) q
      (fun j _ => hf j) (fun j _ => hnode j) hu
    obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
    have hi' : ‖coarseNodalIntegralC hJ s h (coarseDerivativeSamples prior hJ s h z k) q u‖≤
        216*(J:ℝ)*(20000*L)*(2*h) := hi.trans
      (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h) (by positivity))
    rw [coarseJacobianComplex]
    calc
      _ = ‖(coarseEulerJacobianComplex prior s z u-clmComplexEuclidean (ContinuousLinearMap.id ℝ _))+
          coarseNodalIntegralC hJ s h (coarseDerivativeSamples prior hJ s h z k) q u‖ := by congr 1; abel
      _ ≤ 36*h*L+216*(J:ℝ)*(20000*L)*(2*h) :=
        (norm_add_le _ _).trans (add_le_add (hE q u hu) hi')
      _ ≤ _ := by nlinarith [mul_pos hh hL]

/-- The bounded holomorphic derivative field is supplied only for the old certified rows. -/
theorem coarseFieldDerivativeComplex_prefix_analytic (hm : m≤J) (k : ℕ) (hk : k≤m) (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) (20000*L)
      (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q) :=
  analyticOnBernsteinEllipse_coarseFieldDerivativeComplex cρ prior hJ s h Cstar z b d1 L p h3 hC k
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k hk)
    q (fun u hu => (coarseJacobianComplex_prefix_bound cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm k (by omega) q u hu).trans p.complexJacobian_margin)

end SqrtDiffusion.RhoStar.ExpG

