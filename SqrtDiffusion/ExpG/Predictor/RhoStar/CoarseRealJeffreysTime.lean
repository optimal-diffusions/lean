import SqrtDiffusion.Predictor.RhoStar.CoarseRealJeffreysTime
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreys

set_option linter.unusedSectionVars false

/-! # The real coarse-panel Jeffreys estimate retains the original time displacement

The interpolation mass is at most (t−s)/(3h); the centered Euler offset is
at most 17(t−s)h. Neither term is flattened to a whole-step budget.
-/
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion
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

/-- The genuine actual-posterior Jeffreys bound has its linear and quadratic time factors. -/
theorem jeffreysDiv_coarseHullCurve_le_time (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≤
      ENNReal.ofReal ((2/3)*((t-s)/h)*Q +
        1792*(17*(t-s)*h*positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨hfin,hbound⟩ := jeffreysDiv_coarseHullCurve_le cρ prior J s h Cstar z d q hJ hh h3 hC hT hc t ht
  refine ⟨hfin,hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hell : (t:ℂ)∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) (rhoJ_ge_one cρ J) ht
  obtain ⟨_,_,_,hcoef,_,_,hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hell
  obtain ⟨w,hw,hwh,hl,hr⟩ := directCoarsePanel_geometry J s hh q
  have ht' : s+w≤t ∧ t≤s+w+w := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  have ht0 : 0≤t-s := by linarith
  have ht1 : t≤s+h := by linarith
  have hnorm : ‖(t:ℂ)-(s:ℂ)‖=t-s := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0]
  rw [hnorm] at hcu
  have hcRe := (Complex.abs_re_le_norm (Predictor.hullEulerOffset s h (t:ℂ))).trans hcu
  have hK (i : HullIndex J) : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h i)
        (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d i))).toReal≤Q := by
    have hp : klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h i)
          (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d i))≤ENNReal.ofReal Q :=
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans hT.kl
    simpa only [ENNReal.toReal_ofReal hT.Q_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have hmass : (∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re)≤(t-s)/(3*h) := by
    have he := (sum_re_directHullWeight_le hJ s hh h3 Cstar (rhoJ_ge_one cρ J)
      (rhoJ_le_21_20 cρ J) q hell).1
    simpa only [hullWeightsAt,Fintype.sum_prod_type,he] using
      hullTotalWeight_real_le_time hh (by linarith) ht1
  have hweighted : (∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re *
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (hullTestedTime s h i)
        (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d i))).toReal)≤((t-s)/(3*h))*Q := by
    calc
      _ ≤ ∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re*Q :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK i) (hcoef i.1.1 i.1.2 i.2).1.le
      _ = (∑ i : HullIndex J, (hullWeightsAt J s h Cstar (rhoJ cρ J) q (t:ℂ) i).re)*Q :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass hT.Q_nonneg
  have hB : 0≤positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hsq : 1792*(|(Predictor.hullEulerOffset s h (t:ℂ)).re| *positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2≤
      1792*(17*(t-s)*h*positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2 := by
    gcongr
  have harith : 2*(((t-s)/(3*h))*Q) = (2/3)*((t-s)/h)*Q := by ring
  rw [← harith]
  linarith

end SqrtDiffusion.RhoStar.ExpG

