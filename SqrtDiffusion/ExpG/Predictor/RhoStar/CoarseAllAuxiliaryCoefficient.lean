import SqrtDiffusion.Predictor.RhoStar.CoarseAllAuxiliaryCoefficient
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexJacobianInduction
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

/-! # Original derivative DCT coefficients for every old certified row
The panel-local holomorphic supplier is derived from G_m; no decay callback is assumed. -/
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

/-- Scaled derivative coefficients of every actual old row have no ambient-dimension loss. -/
theorem coarseAuxiliaryCoefficientDerivative_prefix (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (q r : Fin J) :
    (rhoJ cρ J)^r.val*Real.sqrt (clmFrobeniusSq
      (coarsePotentialCoefficientDeriv prior hJ s h k0 z q r))≤1080000*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)
  have hf := coarseFieldDerivativeComplex_prefix_analytic cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k0.val hk0 q
  have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ)
      (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k0.val q)=
      fun j => clmComplexEuclidean (coarsePotentialValuesDeriv prior hJ s h k0 z q j) := by
    funext j
    unfold lobattoNodalData
    have hu := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q))
      (rhoJ_ge_one cρ (N+1)) (lobattoNode_mem hJ _ _ hab.le j)
    have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
      (rhoJ_ge_one cρ (N+1)) (rhoJ_le_21_20 cρ (N+1)) q hu
    rw [coarseFieldDerivativeComplex_real cρ prior hJ s h Cstar z p.step_pos (by linarith)
      k0.val q (lobattoNode_mem hJ _ _ hab.le j) hς]
    rfl
  have hb := rhoJ_coeff_54 cρ hN hab hf r
  rw [hd] at hb
  have hm := map_lobattoChebyshevCoefficient clmComplexEuclidean
    (fun j => coarsePotentialValuesDeriv prior hJ s h k0 z q j) r
  rw [← hm,norm_clmComplexEuclidean] at hb
  change (rhoJ cρ (N+1))^r.val*Real.sqrt (clmFrobeniusSq
    (lobattoChebyshevCoefficient N (fun j => coarsePotentialValuesDeriv prior hJ s h k0 z q j) r))≤_
  convert hb using 1
  ring

end SqrtDiffusion.RhoStar.ExpG

