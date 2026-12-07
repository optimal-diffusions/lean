import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment

set_option linter.unusedSectionVars false

/-! # Actual holomorphic scalar covariance trace, without an ambient-dimension bound -/
noncomputable section
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (actualHullMoment_apply actualHullMoment_second PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor
open scoped BigOperators ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

theorem differentiableOn_coarseHullScalarTrace {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseHullScalarTrace cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) := by
  have hs := DifferentiableOn.sum (u := Finset.univ)
    (A := fun i u => coarseHullCovariance cρ prior J s h Cstar z d q u i i)
    (fun i _ => differentiableOn_coarseHullCovariance cρ prior J s h Cstar z d q hexp i i)
  convert hs using 1
  ext u
  simp only [coarseHullScalarTrace,Finset.sum_apply]

/-- Exact normalized moment identification on the actual slab; no trace estimate is input. -/
theorem coarseHullScalarTrace_eq_weighted {D : ℝ} (hexp : PosteriorExpMoment prior s z (ϑ) D)
    (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0)
    (ha : u∈coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) :
    coarseHullScalarTrace cρ prior J s h Cstar z d q u=
      Complex.exp (u-(s:ℂ))^2 * complexScalarCovarianceTrace (μ := Channel.posterior prior s z)
        (coarseHullDensity cρ prior J s h Cstar z d q u) (Channel.posteriorFluctuation prior s z) := by
  have heq := coarseHullDensity_eq_hullLikelihood cρ prior J s h Cstar z d q hJ hh hC u hς
  have hslab := ha.1
  rw [coarseHullCoeff_eq cρ hς] at hslab
  have hm (i : ι) : coarseHullCenteredMean cρ prior J s h Cstar z d q u i=
      complexWeightedMean (Channel.posterior prior s z) (coarseHullDensity cρ prior J s h Cstar z d q u)
        (Channel.posteriorFluctuation prior s z) i := by
    unfold coarseHullCenteredMean
    rw [coarseHullCoeff_eq cρ hς,heq]
    exact actualHullMoment_apply prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp hslab i
  have hs (i : ι) := actualHullMoment_second prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp hslab i i
  unfold coarseHullScalarTrace coarseHullCovariance complexScalarCovarianceTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coarseHullCoeff_eq cρ hς,hs i |>.2,hm i,heq]
  ring

variable (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
variable (hc : 64*(34*h^2)*(positiveTrajectoryBudget L D Q δ+
  Real.log (16/(((2*ϑ/5))*min 1 L)))≤(2*ϑ/5))
variable (heps : 3584*(34*h^2*positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2≤32*interpolationRemainderConstant 2*Q)
variable (hsmall : 64*interpolationRemainderConstant 2*Q≤1/144)
include hJ hh h3 hC hT hc heps hsmall

/-- The actual complex density is normalized and its true scalar trace has an intrinsic budget. -/
theorem coarseHullScalarTrace_norm_le {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    (∫ y,coarseHullDensity cρ prior J s h Cstar z d q u y ∂Channel.posterior prior s z)=1 ∧
      ‖coarseHullScalarTrace cρ prior J s h Cstar z d q u‖≤1200/ϑ*positiveTrajectoryBudget L D Q δ := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  let H := coarseHullDensity cρ prior J s h Cstar z d q u
  let U := Channel.posteriorFluctuation prior s z
  let μ := Channel.posterior prior s z
  have hA := coarseHullDensity_absolute_moment cρ prior J s h Cstar z d q hJ hh h3 hC hT hc heps hsmall hu
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hHm : Measurable H := by
    dsimp [H]
    rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh (by linarith) u hς]
    exact measurable_channelComplexTiltDensity prior s z _
  have hUm : Measurable U := measurable_posteriorFluctuation s z
  have hpoint (y : EuclideanSpace ℝ ι) : ‖U y‖^2≤channelExpMomentStatistic prior s z y :=
    le_add_of_nonneg_right (abs_nonneg _)
  have hi₂ : Integrable (fun y => ‖H y‖*‖U y‖^2) μ := by
    apply hA.2.2.2.1.mono' (by fun_prop)
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hpoint y) (norm_nonneg _)
  have hb₂ : (∫ y,‖H y‖*‖U y‖^2 ∂μ)≤60/ϑ*positiveTrajectoryBudget L D Q δ :=
    (integral_mono hi₂ hA.2.2.2.1 (fun y => mul_le_mul_of_nonneg_left (hpoint y) (norm_nonneg _))).trans hA.2.2.2.2
  have hM0 : 0≤∫ y,‖H y‖*‖U y‖^2 ∂μ := integral_nonneg (fun _ => by positivity)
  have hbT : ‖complexScalarCovarianceTrace (μ := μ) H U‖≤300/ϑ*positiveTrajectoryBudget L D Q δ := by
    apply (norm_complexScalarCovarianceTrace_le H U hHm hUm hA.2.1 hi₂).trans
    calc
      _ ≤ (1+4)*(∫ y,‖H y‖*‖U y‖^2 ∂μ) :=
        mul_le_mul_of_nonneg_right (by linarith [hA.2.2.1]) hM0
      _ ≤ (1+4)*(60/ϑ*positiveTrajectoryBudget L D Q δ) := mul_le_mul_of_nonneg_left hb₂ (by norm_num)
      _ = _ := by ring
  have ha := panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have heq := coarseHullScalarTrace_eq_weighted cρ prior J s h Cstar z d q hT.exp_start hJ hh (by linarith) u hς ha
  have hv := (complexTimeDenominator_on_panel cρ s hh h3 q hu).2.2.2.1
  refine ⟨hA.1,?_⟩
  rw [heq,Complex.norm_mul,Complex.norm_pow]
  calc
    _ ≤ 4*(300/ϑ*positiveTrajectoryBudget L D Q δ) :=
      mul_le_mul (by nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))]) hbT (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end SqrtDiffusion.RhoStar.ExpG

