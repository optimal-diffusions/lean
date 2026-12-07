import SqrtDiffusion.Algorithm.Execution.CoarseWeightedKL
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullJeffreys
import SqrtDiffusion.Predictor.HullWeightTimeBound
import SqrtDiffusion.Parameters.CoarseWeightedRadialBudget

/-! # Original accepted prefixes supply the weighted radial hypotheses and time costs -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

theorem PositiveTrajectoryTested.weightedEulerHyp {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ) (σ : κ → ℂ)
    (hre : ∀ i, 0≤(σ i).re) (hsector : ∀ i, |(σ i).im|≤(σ i).re)
    (hcap : ∑ i, (σ i).re≤weightedEulerCap) :
    WeightedEulerHyp (Channel.posterior prior s z) (fun i => Channel.posterior prior (u i) (x i))
      σ (trajStat prior s z u x none) (channelExpMomentStatistic prior s z) (1/80)
      (positiveTrajectoryBudget L D Q δ) := by
  have hi := integrable_channelComplexTilt_signal prior s z
  have hc := hT.common_exp
  refine
    { absolutelyContinuous := fun i => posterior_pair_absolutelyContinuous prior (u i) s (x i) z
      finiteKL := fun i => klDiv_posterior_pair_ne_top prior s (u i) z (x i)
      re_nonneg := hre
      sector := hsector
      mass := hcap
      measurable_S := measurable_trajStat prior s z u x none
      integrable_S := hi.const_inner (z-Channel.posteriorMean prior s z)
      centered_S := ?_
      measurable_Θ := measurable_channelExpMomentStatistic s z
      nonneg_Θ := channelExpMomentStatistic_nonneg s z
      bound_S := ?_
      theta_pos := by norm_num
      one_le_D := hT.one_le_budget
      exp_integrable_base := hc.1.1
      exp_bound_base := hc.1.2
      exp_integrable_tested := fun i => (hc.2 i).1
      exp_bound_tested := fun i => (hc.2 i).2 }
  · change (∫ y, ⟪z-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫
      ∂Channel.posterior prior s z)=0
    rw [integral_inner hi,Channel.integral_posteriorFluctuation,inner_zero_right]
  · intro y
    exact le_add_of_nonneg_left (sq_nonneg _)

def coarseHullWeightedRadialLog (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (u χ : ℂ) : ℂ :=
  weightedEulerLogPartition (Channel.posterior prior s z)
    (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (26/25) z d a))
    (hullWeightsAt J s h Cstar (26/25) q u)
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d) none)
    (Predictor.hullEulerOffset s h u) χ

end SqrtDiffusion.Posterior
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

theorem coarseTrajectory_prior_weighted_hyp (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    WeightedEulerHyp (Channel.posterior prior s (z w))
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) n) a))
      (hullWeightsAt J s h Cstar (26/25) q u)
      (trajStat prior s (z w) (hullTestedTime s h)
        (hullAuxPoint prior J s h Cstar (26/25) (z w) (coarsePriorCoefficient prior hJ s h (z w) n)) none)
      (channelExpMomentStatistic prior s (z w)) (1/80) (coarseTrajectoryDbar J b d1 h L Cstar) := by
  have hT := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  obtain ⟨_,_,_,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  exact hT.weightedEulerHyp _ hσ.re_nonneg hσ.im_le hσ.sum_re_le

/-- Both the sharp time cost and uniform disk cost are derived from the original prefix. -/
theorem coarseTrajectory_prior_radial_costs (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    let W := weightedEulerKL (Channel.posterior prior s (z w))
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) n) a)) (hullWeightsAt J s h Cstar (26/25) q u)
    let T := ‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/(1/80)
    W≤8*‖u-(s:ℂ)‖/(h*b) ∧ W≤4/b ∧ T≤17*‖u-(s:ℂ)‖/(h*b) ∧ T≤34/b := by
  intro W T
  have hb := p.b_pos
  have hh := p.step_pos
  have hT := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  have hD : 0≤coarseTrajectoryDbar J b d1 h L Cstar := by
    have := hT.one_le_budget
    exact (by norm_num : (0:ℝ)≤1).trans this
  obtain ⟨_,_,hs,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  have hk := coarseTrajectory_prior_ellipse_weighted_kl prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hrate : (if n=0 then 2/b else 4/b)≤4/b := by
    split
    · exact div_le_div_of_nonneg_right (by norm_num) hb.le
    · exact le_rfl
  have hre : 0≤(hullTotalWeight s h u).re := by
    rw [←hs,Complex.re_sum]
    exact Finset.sum_nonneg (fun a _ => hσ.re_nonneg a)
  have hw : W≤(4/b)*‖hullTotalWeight s h u‖ :=
    hk.trans ((mul_le_mul_of_nonneg_right hrate hre).trans
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)))
  have hc := norm_hullEulerOffset_le hh h3 hus
  have hcu : ‖hullEulerOffset s h u‖≤34*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have hguard := p.weightedEuler_Dbar_guard
  refine ⟨?_,?_,?_,?_⟩
  · exact hw.trans ((mul_le_mul_of_nonneg_left (norm_hullTotalWeight_le_time hh hus)
      (by positivity)).trans_eq (by ring))
  · have hn : ‖hullTotalWeight s h u‖≤1 := by
      rw [←hs]
      exact hσ.mass.trans (by norm_num)
    exact hw.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring))
  · calc
      T≤(17*‖u-(s:ℂ)‖*h)*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD) (by norm_num)
      _ = (17*‖u-(s:ℂ)‖/(h*b))*(h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/(1/80)) := by
        field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hguard (by positivity)

  · calc
      T≤(34*h^2)*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcu hD) (by norm_num)
      _ = (34/b)*(h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/(1/80)) := by
        field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hguard (by positivity)

theorem coarseTrajectory_prior_radial_guard (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    2*weightedEulerPartitionConstant*weightedEulerKL (Channel.posterior prior s (z w))
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) n) a)) (hullWeightsAt J s h Cstar (26/25) q u) +
      32*(‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))≤1/16 := by
  obtain ⟨_,hW,_,hT⟩ := coarseTrajectory_prior_radial_costs prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hC0 : 0≤weightedEulerPartitionConstant := (by norm_num : (0:ℝ)≤4).trans weightedEulerPartitionConstant_ge
  calc
    _ ≤ 2*weightedEulerPartitionConstant*(4/b)+32*(34/b) :=
      add_le_add (mul_le_mul_of_nonneg_left hW (by positivity)) (mul_le_mul_of_nonneg_left hT (by norm_num))
    _ = (8*weightedEulerPartitionConstant+1088)/b := by ring
    _ ≤ _ := p.weightedEuler_disk_guard

theorem coarseTrajectory_prior_radial_M_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    (4*weightedEulerPartitionConstant+4)*weightedEulerKL (Channel.posterior prior s (z w))
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) n) a)) (hullWeightsAt J s h Cstar (26/25) q u) +
      64*(‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))≤
      (32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  obtain ⟨hW,_,hT,_⟩ := coarseTrajectory_prior_radial_costs prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hC0 : 0≤weightedEulerPartitionConstant := (by norm_num : (0:ℝ)≤4).trans weightedEulerPartitionConstant_ge
  exact (add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
    (mul_le_mul_of_nonneg_left hT (by norm_num))).trans_eq (by ring)

theorem coarseTrajectory_prior_radial_log_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) {χ : ℂ} (hχ : ‖χ-1‖≤weightedEulerRadius) :
    ‖coarseHullWeightedRadialLog (prior := prior) J s h Cstar (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) q u χ‖≤
      (32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  have hweighted := coarseTrajectory_prior_weighted_hyp prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hs := coarseTrajectory_prior_radial_guard prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hb := (hweighted.log_partition_control (hullEulerOffset s h u) hs hχ).2.2.2.2.2.2.2
  exact hb.trans (coarseTrajectory_prior_radial_M_bound prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu)

theorem coarseTrajectory_prior_channelJeffreys_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    let p_u : EulerTiltParameter ι := (u-(s:ℂ),
      hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (z w) n) u)
    Integrable (fun y => channelComplexTiltDensity prior s (z w) p_u y *
      channelCenteredTiltExponent prior s (z w) p_u y) (Channel.posterior prior s (z w)) ∧
    ‖channelComplexCenteredJeffreys prior s (z w) p_u‖≤
      (2/weightedEulerRadius)*(32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  intro p_u
  have hweighted := coarseTrajectory_prior_weighted_hyp prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hs := coarseTrajectory_prior_radial_guard prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  obtain ⟨hi,hd⟩ := deriv_weightedEulerLogPartition_hull_eq_channelJeffreys prior (by omega : J≠0)
    s p.step_pos (by linarith : 0<Cstar) (by norm_num : (0:ℝ)<26/25) q u hς
    (z w) (coarsePriorCoefficient prior hJ s h (z w) n) hweighted hs
  have hb := (hweighted.logPartition_cauchy_bound (hullEulerOffset s h u) hs).2
  rw [hd] at hb
  refine ⟨hi, hb.trans ?_⟩
  have hr : 0≤2/weightedEulerRadius := by rw [weightedEulerRadius_eq]; positivity
  exact (mul_le_mul_of_nonneg_left
    (coarseTrajectory_prior_radial_M_bound prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu) hr).trans_eq (by ring)

theorem coarseTrajectory_prior_centeredJeffreys_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarseHullCenteredJeffreys prior J s h Cstar (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) q u‖≤
      (2/weightedEulerRadius)*(32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  rw [coarseHullCenteredJeffreys_eq_channel prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q (by omega : J≠0) p.step_pos (by linarith) u hς]
  exact (coarseTrajectory_prior_channelJeffreys_bound prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q hu).2

theorem coarseTrajectory_prior_centeredJeffreys_analytic (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) :
    AnalyticOnNhd ℂ (coarseHullCenteredJeffreys prior J s h Cstar (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) q)
      (panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) (26/25)) := by
  have hT := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  have hopen := analyticOnNhd_coarseHullCenteredJeffreys prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q hT.exp_start
  exact hopen.mono (panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q (by omega : J≠0) p.step_pos h3 hC hT p.tilt_guard)


end SqrtDiffusion.Algorithm.Execution
