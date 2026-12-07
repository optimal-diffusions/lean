import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Original accepted prefixes supply the weighted radial hypotheses and time costs -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

theorem coarseTrajectory_prior_weighted_hyp (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    WeightedEulerHyp (Channel.posterior prior s z)
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z n) a))
      (hullWeightsAt J s h Cstar (rhoJ cρ J) q u)
      (trajStat prior s z (hullTestedTime s h)
        (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePriorCoefficient prior hJ s h z n)) none)
      (channelExpMomentStatistic prior s z) ((2*ϑ/5)) (coarseTrajectoryDbar J b d1 h L Cstar) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  obtain ⟨_,_,_,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  exact hT.weightedEulerHyp _ hσ.re_nonneg hσ.im_le hσ.sum_re_le

/-- Both the sharp time cost and uniform disk cost are derived from the original prefix. -/
theorem coarseTrajectory_prior_radial_costs (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    let W := weightedEulerKL (Channel.posterior prior s z)
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z n) a)) (hullWeightsAt J s h Cstar (rhoJ cρ J) q u)
    let T := ‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5))
    W≤8*‖u-(s:ℂ)‖/(h*b) ∧ W≤4/b ∧ T≤17*‖u-(s:ℂ)‖/(h*b) ∧ T≤34/b := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  intro W T
  have hb := p.b_pos
  have hh := p.step_pos
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  have hD : 0≤coarseTrajectoryDbar J b d1 h L Cstar := by
    have := hT.one_le_budget
    exact (by norm_num : (0:ℝ)≤1).trans this
  obtain ⟨_,_,hs,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hk := coarseTrajectory_prior_ellipse_weighted_kl cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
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
      T≤(17*‖u-(s:ℂ)‖*h)*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD) (by positivity)
      _ = (17*‖u-(s:ℂ)‖/(h*b))*(h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5))) := by
        field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hguard (by positivity)

  · calc
      T≤(34*h^2)*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcu hD) (by positivity)
      _ = (34/b)*(h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5))) := by
        field_simp
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hguard (by positivity)

theorem coarseTrajectory_prior_radial_guard (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    2*weightedEulerPartitionConstant*weightedEulerKL (Channel.posterior prior s z)
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z n) a)) (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) +
      32*(‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)))≤1/16 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨_,hW,_,hT⟩ := coarseTrajectory_prior_radial_costs cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hC0 : 0≤weightedEulerPartitionConstant := (by norm_num : (0:ℝ)≤4).trans weightedEulerPartitionConstant_ge
  calc
    _ ≤ 2*weightedEulerPartitionConstant*(4/b)+32*(34/b) :=
      add_le_add (mul_le_mul_of_nonneg_left hW (by positivity)) (mul_le_mul_of_nonneg_left hT (by norm_num))
    _ = (8*weightedEulerPartitionConstant+1088)/b := by ring
    _ ≤ _ := p.weightedEuler_disk_guard

theorem coarseTrajectory_prior_radial_M_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    (4*weightedEulerPartitionConstant+4)*weightedEulerKL (Channel.posterior prior s z)
      (fun a => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z n) a)) (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) +
      64*(‖hullEulerOffset s h u‖*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)))≤
      (32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨hW,_,hT,_⟩ := coarseTrajectory_prior_radial_costs cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hC0 : 0≤weightedEulerPartitionConstant := (by norm_num : (0:ℝ)≤4).trans weightedEulerPartitionConstant_ge
  exact (add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
    (mul_le_mul_of_nonneg_left hT (by norm_num))).trans_eq (by ring)

theorem coarseTrajectory_prior_channelJeffreys_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    let p_u : EulerTiltParameter ι := (u-(s:ℂ),
      hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h z n) u)
    Integrable (fun y => channelComplexTiltDensity prior s z p_u y *
      channelCenteredTiltExponent prior s z p_u y) (Channel.posterior prior s z) ∧
    ‖channelComplexCenteredJeffreys prior s z p_u‖≤
      (2/weightedEulerRadius)*(32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  intro p_u
  have hweighted := coarseTrajectory_prior_weighted_hyp cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hs := coarseTrajectory_prior_radial_guard cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  obtain ⟨hi,hd⟩ := deriv_weightedEulerLogPartition_hull_eq_channelJeffreys prior (by omega : J≠0)
    s p.step_pos (by linarith : 0<Cstar) (rhoJ_pos cρ J) q u hς
    z (coarsePriorCoefficient prior hJ s h z n) hweighted hs
  have hb := (hweighted.logPartition_cauchy_bound (hullEulerOffset s h u) hs).2
  rw [hd] at hb
  refine ⟨hi, hb.trans ?_⟩
  have hr : 0≤2/weightedEulerRadius := by rw [weightedEulerRadius_eq]; positivity
  exact (mul_le_mul_of_nonneg_left
    (coarseTrajectory_prior_radial_M_bound cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm n hn q hu) hr).trans_eq (by ring)

theorem coarseTrajectory_prior_centeredJeffreys_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseHullCenteredJeffreys cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z n) q u‖≤
      (2/weightedEulerRadius)*(32*weightedEulerPartitionConstant+1120)*‖u-(s:ℂ)‖/(h*b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarseHullCenteredJeffreys_eq_channel cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z n) q (by omega : J≠0) p.step_pos (by linarith) u hς]
  exact (coarseTrajectory_prior_channelJeffreys_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu).2

end SqrtDiffusion.RhoStar.ExpG

