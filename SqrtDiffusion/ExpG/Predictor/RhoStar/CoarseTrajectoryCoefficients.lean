import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal sampled coefficients of the actual coarse trajectory

The old kth array is sampled from P_k; no second auxiliary scaling is inserted. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]

/-- The real sampled DCT-I coefficients receive the already-proved constant 54. -/
theorem coarseCoefficient_hull_bound (Cstar : ℝ)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*ϑ/5)) * min 1 L))) ≤ (2*ϑ/5))
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / ((2*ϑ/5)))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) (q r : Fin J) :
    (rhoJ cρ J)^r.val * ‖coarseCoefficient hJ
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (coarseHullCurve prior J s h z d q)) q r‖ ≤
      54 * (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L)) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨N, rfl⟩ : ∃ N, J = N+1 := ⟨J-1, by omega⟩
  have hN : 0 < N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh q)
  have hf := analyticOnBernsteinEllipse_coarseHullField cρ prior (N+1) s h Cstar z d q
    (by omega) hh h3 hC hT hc heps
  have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (coarseHullField cρ prior (N+1) s h Cstar z d q) =
      fun j => realEuclideanComplexification
        (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
          (coarseHullCurve prior (N+1) s h z d q) q j) := by
    funext j
    unfold lobattoNodalData directCoarseSamples
    apply coarseHullField_real cρ prior (N+1) s h z d q Cstar (by omega) hh (by linarith)
    apply hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
      (rhoJ_ge_one cρ (N+1)) (rhoJ_le_21_20 cρ (N+1)) q
    exact ofReal_mem_panelEllipse hab (rhoJ_ge_one cρ (N+1))
      (lobattoNode_mem hJ _ _ hab.le j)
  have hb := rhoJ_coeff_54 cρ hN hab hf r
  rw [hd] at hb
  have hm := map_lobattoChebyshevCoefficient realEuclideanComplexification.toLinearMap
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
      (coarseHullCurve prior (N+1) s h z d q) q) r
  simp only [LinearIsometry.coe_toLinearMap] at hm
  rw [← hm, LinearIsometry.norm_map] at hb
  simp only [coarseCoefficient, Fin.cast_eq_self]
  convert hb using 1
  rfl
end SqrtDiffusion.RhoStar.ExpG

