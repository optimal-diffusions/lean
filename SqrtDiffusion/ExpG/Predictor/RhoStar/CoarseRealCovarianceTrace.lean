import SqrtDiffusion.Predictor.RhoStar.CoarseRealCovarianceTrace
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealMoment

set_option linter.unusedSectionVars false

/-! # Effective real covariance traces and the signed scalar trace contribution

Both actual traces are controlled from normalized posterior exponential moments.
The negative scalar contribution is bounded in absolute value; its sign is not
used to discard it under possibly signed finite interpolation weights.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested)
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

/-- The starting and actual later covariance traces retain their physical scaling. -/
theorem coarseHullCurve_covariance_traces (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior s z)≤5/(2*ϑ)*positiveTrajectoryBudget L D Q δ) ∧
    (0≤Channel.operatorTrace (Channel.posteriorCovariance prior t (coarseHullCurve prior J s h z d q t)) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior t (coarseHullCurve prior J s h z d q t))≤
        Real.exp (t-s)^2*(5/ϑ*(positiveTrajectoryBudget L D Q δ+Real.log 4))) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  have hs := posteriorCovariance_trace_nonneg_le_statistic prior s s z z
  simp only [sub_self,Real.exp_zero,one_pow,one_mul] at hs
  have he := hT.common_exp.1
  have hm := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by positivity : (0:ℝ)<(2*ϑ/5)) he.1 he.2
  have hb : (∫ y, channelExpMomentStatistic prior s z y ∂Channel.posterior prior s z)≤
      5/(2*ϑ)*positiveTrajectoryBudget L D Q δ := by convert hm.2 using 1; field_simp
  have htC := posteriorCovariance_trace_nonneg_le_statistic prior s t z (coarseHullCurve prior J s h z d q t)
  have htB := (coarseHullCurve_statistic_mean cρ prior J s h Cstar z d q hJ hh h3 hC hT hc t ht).2
  exact ⟨⟨hs.1,hs.2.trans hb⟩,htC.1,htC.2.trans (mul_le_mul_of_nonneg_left htB (sq_nonneg _))⟩

/-- The exact negative scalar covariance contribution has a vanishing-at-start absolute bound. -/
theorem coarseHullCurve_scalar_trace (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    let v := Real.exp (t-s)
    let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior t (coarseHullCurve prior J s h z d q t))
    let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s z);
    -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 ∧
    abs (-(v-1)/(2*v)*(Ct+v^2*Cs)) ≤70/ϑ*(t-s)*positiveTrajectoryBudget L D Q δ := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  dsimp only
  let v := Real.exp (t-s)
  let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior t (coarseHullCurve prior J s h z d q t))
  let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s z)
  let B := positiveTrajectoryBudget L D Q δ
  change -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 ∧ abs (-(v-1)/(2*v)*(Ct+v^2*Cs)) ≤70/ϑ*(t-s)*B
  obtain ⟨hs,hCt⟩ := coarseHullCurve_covariance_traces cρ prior J s h Cstar z d q hJ hh h3 hC hT hc t ht
  have hB : 1≤B := hT.one_le_budget
  obtain ⟨a,ha,hah,hl,hr⟩ := directCoarsePanel_geometry J s hh q
  have ht' : s+a≤t ∧ t≤s+a+a := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  have hτ : 0<t-s := by linarith
  have hτh : t-s≤h := by linarith
  have hv : 0<v := Real.exp_pos _
  have hv1 : 1≤v := Real.one_le_exp hτ.le
  have hv2 : v≤2 := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num))
  have hvSq : v^2≤4 := by nlinarith
  have hlog : Real.log (4:ℝ)≤2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hκ : 0 < 5/ϑ := by positivity
  have hcost : Ct+v^2*Cs≤70/ϑ*B := by
    have hμ : 0≤5/ϑ*(B+Real.log 4) := by have := Real.log_nonneg (show (1:ℝ)≤4 by norm_num); positivity
    have hCt' : Ct≤4*(5/ϑ*(B+Real.log 4)) :=
      hCt.2.trans (mul_le_mul_of_nonneg_right hvSq hμ)
    have hCs' : v^2*Cs≤4*(5/(2*ϑ)*B) := mul_le_mul hvSq hs.2 hs.1 (by positivity)
    have e1 : 70/ϑ*B = 5/ϑ*(14*B) := by field_simp; norm_num
    have e2 : 4*(5/(2*ϑ)*B) = 5/ϑ*(2*B) := by field_simp; ring
    rw [e1]
    have : 5/ϑ*(4*(B+Real.log 4)+2*B) ≤ 5/ϑ*(14*B) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ.le
    nlinarith
  have hsum : 0≤Ct+v^2*Cs := add_nonneg hCt.1 (mul_nonneg (sq_nonneg _) hs.1)
  have hfactor : (v-1)/(2*v)≤t-s := by
    apply (div_le_iff₀ (by positivity)).2
    have hex := Real.add_one_le_exp (-(t-s))
    have hinv : Real.exp (-(t-s))=1/v := by dsimp [v]; rw [Real.exp_neg,one_div]
    rw [hinv] at hex
    have hm := mul_le_mul_of_nonneg_left hex hv.le
    field_simp at hm
    nlinarith
  have hfac0 : 0≤(v-1)/(2*v) := div_nonneg (by linarith) (by positivity)
  have hnonpos : -(v-1)/(2*v)*(Ct+v^2*Cs)≤0 := by
    rw [neg_div,neg_mul]; exact neg_nonpos.mpr (mul_nonneg hfac0 hsum)
  refine ⟨hnonpos,?_⟩
  rw [abs_of_nonpos hnonpos,neg_div,neg_mul,neg_neg]
  calc _ ≤ (t-s)*(70/ϑ*B) := mul_le_mul hfactor hcost hsum hτ.le
       _ = _ := by ring

end SqrtDiffusion.RhoStar.ExpG

