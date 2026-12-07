import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Convergence neighborhoods derived for the actual posterior hull statistics -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual source guard gives strict room for the residual exponent. -/
theorem PositiveTrajectoryTested.tilt_norm_lt {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (h : PositiveTrajectoryTested θ prior s z u x L D Q δ) {c : ℂ}
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*θ/5)) * min 1 L))) ≤ (2*θ/5)) :
    2 * ‖c‖ < θ := by
  have hθ := h.theta_pos
  have hle := h.theta_le
  have he : 0 < min 1 L := lt_min (by norm_num) h.scale_pos
  have hden : ((2*θ/5):ℝ) * min 1 L ≤ (2*θ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by positivity : (0:ℝ) ≤ (2*θ/5))
  have hlog : 0 ≤ Real.log (16 / (((2*θ/5)) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have hD := h.one_le_budget
  nlinarith [norm_nonneg c]

/-- The whole weighted domain is obtained from the genuine starting moment and actual tested laws. -/
theorem mem_interior_hullDomain_traj {E : Type*} [NormedAddCommGroup E] (s : ℝ) (z : EuclideanSpace ℝ ι)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (θ) D) {V : EuclideanSpace ℝ ι → E}
    (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + channelExpMomentStatistic prior s z y)
    (σ : κ → ℂ) (c : ℂ) (hre : ∀ i, 0 < (σ i).re)
    (hcap : 2 * ∑ i, (σ i).re < 1) (hc : 2 * ‖c‖ < θ) :
    (fun i => (trajCoeff σ c i).re) ∈ interior
      (hullDomain (Channel.posterior prior s z) V (trajStat prior s z u x)) := by
  have hgΘ (y : EuclideanSpace ℝ ι) : |trajStat prior s z u x none y| ≤
      channelExpMomentStatistic prior s z y := by
    unfold trajStat channelExpMomentStatistic eulerTiltStatistic
    nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior s z y‖]
  have ht : 2 * |c.re| < θ := (mul_le_mul_of_nonneg_left
    (Complex.abs_re_le_norm c) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hc
  exact mem_interior_hullDomain_option_of_exp hV
    (fun i => measurable_trajStat prior s z u x (some i))
    (integrable_exp_trajStat_some prior s z u x)
    (measurable_trajStat prior s z u x none)
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    hgΘ hbound hexp.1 _ hre hcap ht

end SqrtDiffusion.RhoJ.ExpG

