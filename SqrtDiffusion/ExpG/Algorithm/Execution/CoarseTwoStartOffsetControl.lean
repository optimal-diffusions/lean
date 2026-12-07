import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetControl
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

/-! # Source-paid normalization of the actual combined Euler-offset likelihood -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution
variable {ϑ : ℝ}
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The existing scalar source guard is monotone in the actual offset modulus. -/
theorem coarseTwoStart_offset_norm_guards {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) {c : ℂ} (hc : ‖c‖≤34*h^2) :
    8*‖c‖*coarseTwoStartOffsetBudget J d1≤(ϑ/5) ∧
      32*(‖c‖*coarseTwoStartOffsetBudget J d1/((ϑ/5)))≤1/2 := by
  have hD : 0≤coarseTwoStartOffsetBudget J d1 := le_trans (by norm_num) p.two_start_offset_budget_one
  have hg := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤64)) hD).trans p.two_start_offset_partition_guard
  have hpos : 0 < ϑ/5 := by have := p.theta_pos; positivity
  have hx := mul_nonneg (norm_nonneg c) hD
  constructor
  · nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hpos]; nlinarith

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

end SqrtDiffusion.RhoJ.ExpG

