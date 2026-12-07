import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables
import SqrtDiffusion.Posterior.AbsoluteWeightedMoment
import SqrtDiffusion.Posterior.ComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Genuine absolute mass and polynomial moments on each actual complex hull

The likelihood is normalized by its actual nonzero partition. Absolute mass
and the polynomial budget are derived from the genuine L2 and exponential
suppliers, not assumed as a complex-posterior trace certificate.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

theorem coarseHullDensity_eq_hullLikelihood (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullDensity cρ prior J s h Cstar z d q u=
      hullLikelihood prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)
        (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u) := by
  rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh hC u hς]
  exact (hullLikelihood_hull_eq prior hJ s hh hC (rhoJ_pos cρ J) q u hς z d).symm

variable (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
variable (hc : 64*(34*h^2)*(positiveTrajectoryBudget L D Q δ+
  Real.log (16/((1/80)*min 1 L)))≤1/80)
variable (heps : 3584*(34*h^2*positiveTrajectoryBudget L D Q δ/(1/80))^2≤32*interpolationRemainderConstant 2*Q)
variable (hsmall : 64*interpolationRemainderConstant 2*Q≤1/144)
include hJ hh h3 hC hT hc heps hsmall

/-- Actual normalization, absolute mass, and absolute-statistic L1 with a polynomial budget. -/
theorem coarseHullDensity_absolute_moment {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    let H := coarseHullDensity cρ prior J s h Cstar z d q u
    let μ := Channel.posterior prior s z
    let Θ := channelExpMomentStatistic prior s z
    (∫ y,H y ∂μ)=1 ∧ Integrable (fun y => ‖H y‖) μ ∧ (∫ y,‖H y‖ ∂μ)≤4 ∧
      Integrable (fun y => ‖H y‖*Θ y) μ ∧
      (∫ y,‖H y‖*Θ y ∂μ)≤1920*positiveTrajectoryBudget L D Q δ := by
  intro H μ Θ
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have htilt := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have heq := coarseHullDensity_eq_hullLikelihood cρ prior J s h Cstar z d q hJ hh (by linarith) u hς
  have hcontrol := positiveTrajectory_hull_control hT hσ htilt
  have hL2 := coarseHullDensity_l2 cρ prior J s h Cstar z d q hJ hh h3 hC hT hc heps hu
  have hSq : (∫ y,‖H y-1‖^2 ∂μ)≤1/144 := hL2.2.1.trans (hL2.2.2.trans hsmall)
  have hH2 : MemLp H 2 μ := by
    convert hL2.1.add (memLp_const (1:ℂ)) using 1
    funext y
    simp only [Pi.add_apply]
    exact (sub_add_cancel (H y) 1).symm
  have hWi : Integrable (fun y => ‖H y‖) μ := hH2.norm.integrable (by norm_num)
  have hsub : Integrable (fun y => ‖H y-1‖) μ := hL2.1.norm.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hmass : (∫ y,‖H y‖ ∂μ)≤4 := by
    have hsum : Integrable (fun y => ‖H y-1‖+1) μ := hsub.add (integrable_const (1:ℝ))
    have hm := integral_mono hWi hsum (fun y => by
      simpa only [sub_add_cancel,norm_one] using norm_add_le (H y-1) (1:ℂ))
    rw [integral_add hsub (integrable_const (1:ℝ))] at hm
    have hs := integral_norm_sub_one_le_sqrt hL2.1
    have hb : Real.sqrt (∫ y,‖H y-1‖^2 ∂μ)≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,hSq.trans (by norm_num)⟩
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,mul_one] at hm
    linarith
  have hden : 0<(1/80:ℝ)*min 1 L := mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ)*min 1 L≤1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by norm_num : (0:ℝ)≤1/80)
  have hlog : 0≤Real.log (16/((1/80)*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have hθ : (1/160:ℝ)+‖Predictor.hullEulerOffset s h u‖≤1/80 := by
    nlinarith [hT.one_le_budget,norm_nonneg (Predictor.hullEulerOffset s h u)]
  have hE := hcontrol.2.2.1 (1/160) hθ
  rw [← heq] at hE
  have hHm : Measurable H := by
    dsimp [H]
    rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh (by linarith) u hς]
    exact measurable_channelComplexTiltDensity prior s z _
  have hi := integrable_weighted_statistic_of_exp hHm.norm (measurable_channelExpMomentStatistic s z)
    (fun _ => norm_nonneg _) (channelExpMomentStatistic_nonneg s z) (by norm_num : (0:ℝ)<1/160) hE.1
  have hb := integral_weighted_statistic_le_of_exp hHm.norm (measurable_channelExpMomentStatistic s z)
    (fun _ => norm_nonneg _) (channelExpMomentStatistic_nonneg s z) (by norm_num : (0:ℝ)<1/160)
    hT.one_le_budget hWi hE.1 hmass hE.2
  refine ⟨?_,hWi,hmass,hi,?_⟩
  · simpa only [← heq] using hcontrol.1.1
  · convert hb using 1
    ring

end SqrtDiffusion.RhoStar
