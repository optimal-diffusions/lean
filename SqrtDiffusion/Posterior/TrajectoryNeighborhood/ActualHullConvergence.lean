import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullConvergence
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveControl

/-! # Convergence neighborhoods derived for the actual posterior hull statistics -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

omit [Fintype κ] in
theorem measurable_trajTestedExponent (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : κ) : Measurable (trajTestedExponent prior s z u x i) := by
  unfold trajTestedExponent channelTestedExponent channelEulerTiltExponent channelEulerExponent
  have hU := measurable_posteriorFluctuation (prior := prior) s z
  fun_prop

omit [Fintype κ] in
theorem measurable_trajStat (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : Option κ) : Measurable (trajStat prior s z u x i) := by
  cases i with
  | none =>
    exact (continuous_const.inner continuous_id).measurable.comp
      (measurable_posteriorFluctuation (prior := prior) s z)
  | some i => exact (measurable_trajTestedExponent prior s z u x i).sub_const _

omit [Fintype κ] in
theorem integrable_exp_trajStat_some (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : κ) :
    Integrable (fun y => Real.exp (trajStat prior s z u x (some i) y))
      (Channel.posterior prior s z) := by
  have hi := integrable_exp_channelEulerTiltExponent prior s (u i-s) z
    (channelPosteriorPairDisplacement prior s (u i) z (x i))
  simpa only [trajStat, trajTestedExponent, channelTestedExponent, Real.exp_sub] using
    hi.div_const (Real.exp (∫ y, trajTestedExponent prior s z u x i y ∂Channel.posterior prior s z))

/-- The actual source guard gives strict room for the residual exponent. -/
theorem PositiveTrajectoryTested.tilt_norm_lt {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (h : PositiveTrajectoryTested prior s z u x L D Q δ) {c : ℂ}
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80) :
    2 * ‖c‖ < 1/32 := by
  have he : 0 < min 1 L := lt_min (by norm_num) h.scale_pos
  have hden : (1/80:ℝ) * min 1 L ≤ 1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by norm_num : (0:ℝ) ≤ 1/80)
  have hlog : 0 ≤ Real.log (16 / ((1/80) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have hD := h.one_le_budget
  nlinarith [norm_nonneg c]

/-- The whole weighted domain is obtained from the genuine starting moment and actual tested laws. -/
theorem mem_interior_hullDomain_traj {E : Type*} [NormedAddCommGroup E] (s : ℝ) (z : EuclideanSpace ℝ ι)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) {V : EuclideanSpace ℝ ι → E}
    (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + channelExpMomentStatistic prior s z y)
    (σ : κ → ℂ) (c : ℂ) (hre : ∀ i, 0 < (σ i).re)
    (hcap : 2 * ∑ i, (σ i).re < 1) (hc : 2 * ‖c‖ < 1/32) :
    (fun i => (trajCoeff σ c i).re) ∈ interior
      (hullDomain (Channel.posterior prior s z) V (trajStat prior s z u x)) := by
  have hgΘ (y : EuclideanSpace ℝ ι) : |trajStat prior s z u x none y| ≤
      channelExpMomentStatistic prior s z y := by
    unfold trajStat channelExpMomentStatistic eulerTiltStatistic
    nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior s z y‖]
  have ht : 2 * |c.re| < 1/32 := (mul_le_mul_of_nonneg_left
    (Complex.abs_re_le_norm c) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hc
  exact mem_interior_hullDomain_option_of_exp hV
    (fun i => measurable_trajStat prior s z u x (some i))
    (integrable_exp_trajStat_some prior s z u x)
    (measurable_trajStat prior s z u x none)
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    hgΘ hbound hexp.1 _ hre hcap ht

/-- Linear and quadratic posterior observables fit the same exponential-statistic envelope. -/
theorem norm_fluctuation_le_one_add_statistic (s : ℝ) (z y : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorFluctuation prior s z y‖ ≤ 1 + channelExpMomentStatistic prior s z y := by
  unfold channelExpMomentStatistic eulerTiltStatistic
  nlinarith [sq_nonneg (‖Channel.posteriorFluctuation prior s z y‖-1),
    norm_nonneg (Channel.posteriorFluctuation prior s z y),
    abs_nonneg ⟪z-Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫]

theorem norm_fluctuation_product_le_one_add_statistic (s : ℝ) (z y : EuclideanSpace ℝ ι) (i j : ι) :
    ‖((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)‖ ≤
      1 + channelExpMomentStatistic prior s z y := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hi : |Channel.posteriorFluctuation prior s z y i| ≤ ‖Channel.posteriorFluctuation prior s z y‖ :=
    by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Channel.posteriorFluctuation prior s z y) i
  have hj : |Channel.posteriorFluctuation prior s z y j| ≤ ‖Channel.posteriorFluctuation prior s z y‖ :=
    by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Channel.posteriorFluctuation prior s z y) j
  have hm := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  unfold channelExpMomentStatistic eulerTiltStatistic
  nlinarith [abs_nonneg ⟪z-Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫]
end SqrtDiffusion.Posterior
