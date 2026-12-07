import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment

set_option linter.unusedSectionVars false

/-! # Genuine Jeffreys control for the literal real coarse-panel posterior

The original auxiliary points, weights, fixed ellipse parameter, and scalar
smallness guard discharge the real natural-parameter hull theorem. The result
concerns actual latent posterior laws, not their Hellinger distance. Startup
and canonical-prefix wrappers are separate obligations.
-/
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (posterior_real_hull_jeffreys_le PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]
variable (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
variable (hc : 64*(34*h^2)*(positiveTrajectoryBudget L D Q δ+
  Real.log (16/(((2*ϑ/5))*min 1 L)))≤(2*ϑ/5))
include hJ hh h3 hC hT hc

/-- Weighted tested KL and the quadratic Euler offset control the actual real hull law. -/
theorem jeffreysDiv_coarseHullCurve_le (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≤
      ENNReal.ofReal (2*(∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re *
        (klDiv (Channel.posterior prior s z) (Channel.posterior prior (hullTestedTime s h i)
          (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d i))).toReal) +
        1792*(|(Predictor.hullEulerOffset s h (t:ℂ)).re| *positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  have hell : (t:ℂ)∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) (rhoJ_ge_one cρ J) ht
  obtain ⟨_,hς,_,hcoef,_,_,_⟩ := hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hell
  have hreal := hull_real_time hJ s hh h3 (rhoJ_ge_one cρ J)
    (rhoJ_le_21_20 cρ J) hC q ht
  have hmass : ∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re≤3/8 := by
    have hb := hreal.2.2
    simp only [hullWeightsAt,Fintype.sum_prod_type] at *
    linarith
  have hsmall := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hell
  have hden : 0<((2*ϑ/5):ℝ)*min 1 L := mul_pos (by positivity) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : ((2*ϑ/5):ℝ)*min 1 L≤(2*ϑ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by positivity : (0:ℝ)≤(2*ϑ/5))
  have hlog : 0≤Real.log (16/(((2*ϑ/5))*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have hB : 0≤positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hsmall' : 64*|(Predictor.hullEulerOffset s h (t:ℂ)).re| *positiveTrajectoryBudget L D Q δ≤(2*ϑ/5) := by
    have ha := Complex.abs_re_le_norm (Predictor.hullEulerOffset s h (t:ℂ))
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤64)) hB
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (t:ℂ))]
  apply posterior_real_hull_jeffreys_le prior hT
    (fun i => (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re)
    (fun i => (hcoef i.1.1 i.1.2 i.2).1.le) hmass
    (Predictor.hullEulerOffset s h (t:ℂ)).re hsmall' t _
  intro y
  have he := hull_exponent_representation prior hJ s hh (by linarith : 0<Cstar)
    (rhoJ_pos cρ J) q (t:ℂ) hς z d y
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter,Complex.ofReal_sub]
  rw [hp,channelComplexTiltExponent_real] at he
  have hd : channelPosteriorPairDisplacement prior s t z
      (coarseHullCurve prior J s h z d q t) = hullRealDisplacement J s h d q t := by
    unfold channelPosteriorPairDisplacement coarseHullCurve directEulerCurve
    module
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero,trajTestedExponent] at hre
  simpa only [channelTestedExponent,hd] using hre

end SqrtDiffusion.RhoStar.ExpG

