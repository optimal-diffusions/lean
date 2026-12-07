import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowChordControl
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

/-! # Genuine normalization and moments of the actual two-row chord

No strict positivity of split coefficients is used, so both real chord endpoints
are included. Polynomial moments are derived by weighted exponential domination.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q delta : ℝ}

/-- Genuine moments at nonnegative split weights, including zero weights at either endpoint. -/
theorem positiveTrajectory_hull_weightedCovarianceControl
    (hT : PositiveTrajectoryTested θ prior s z u x L D Q delta)
    {sigma : κ → ℂ} {c : ℂ} {cbar : ℝ} (hsigma : HullCoefficients sigma c cbar)
    (hc : 64*‖c‖*(positiveTrajectoryBudget L D Q delta+
      Real.log (16/(((2*θ/5))*min 1 L)))≤(2*θ/5)) :
    WeightedCovarianceControl (Channel.posterior prior s z)
      (hullLikelihood prior s z u x sigma c) (fun y => Real.exp s • y)
      (4*Real.exp (positiveTrajectoryBudget L D Q delta)) (158*L) := by
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  let H := hullLikelihood prior s z u x sigma c
  let U := Channel.posteriorFluctuation prior s z
  have hcontrol := positiveTrajectory_hull_control hT hsigma hc
  have hden : 0<((2*θ/5):ℝ)*min 1 L := mul_pos (by positivity) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : ((2*θ/5):ℝ)*min 1 L≤(2*θ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by positivity : (0:ℝ)≤(2*θ/5))
  have hlog : 0≤Real.log (16/(((2*θ/5))*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have htheta : ((θ/5):ℝ)+‖c‖≤(2*θ/5) := by
    nlinarith [hT.one_le_budget,norm_nonneg c]
  have he := hcontrol.2.2.1 ((θ/5)) htheta
  have hzero := hcontrol.2.2.1 0 (by linarith : (0:ℝ)+‖c‖≤(2*θ/5))
  simp only [zero_mul,Real.exp_zero,mul_one] at hzero
  have hHm : Measurable H := by
    exact (Complex.continuous_exp.measurable.comp
      (measurable_hullExponent (measurable_trajStat prior s z u x) _)).div_const _
  have hThetaI := integrable_weighted_statistic_of_exp hHm.norm
    (measurable_channelExpMomentStatistic s z) (fun _ => norm_nonneg _)
    (channelExpMomentStatistic_nonneg s z) (by positivity : (0:ℝ)<(θ/5)) he.1
  have hsecond (i j : ι) : Integrable (fun y => ‖H y‖*(U y i*U y j))
      (Channel.posterior prior s z) := by
    apply (hzero.1.add hThetaI).mono' ?_ ?_
    · exact (hHm.norm.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (measurable_posteriorFluctuation (prior := prior) s z) |>.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          (measurable_posteriorFluctuation (prior := prior) s z)))).aestronglyMeasurable
    · filter_upwards [] with y
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hb := norm_fluctuation_product_le_one_add_statistic prior s z y i j
      rw [Complex.norm_real] at hb
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by dsimp [H,U]; ring)
  have hcov := hcontrol.2.2.2.1.1
  have hresult := weightedCovarianceControl_add_const H U hHm
    (measurable_posteriorFluctuation (prior := prior) s z) hzero.1 hcontrol.1.1 hzero.2
    hsecond hcov (Channel.posteriorMean prior s z)
  simpa only [U,Channel.posteriorFluctuation,sub_add_cancel] using hresult

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution
variable {θ : ℝ}
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale θ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (rows : Bool → ℕ) (hrows : ∀ side,rows side≤m)
variable (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hrows hlam hu

end SqrtDiffusion.RhoJ.ExpG

