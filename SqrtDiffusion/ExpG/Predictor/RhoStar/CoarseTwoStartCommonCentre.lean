import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale common_exp_moment_of_hellinger)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision

/-- Genuine integrability at the first starting center for every actual combined vertex. -/
theorem coarseTwoStart_common_exp (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    Integrable (fun y => Real.exp (((2*ϑ/5))*channelExpMomentStatistic prior s (z false) y))
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) ∧
    (∫ y, Real.exp (((2*ϑ/5))*channelExpMomentStatistic prior s (z false) y)
      ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)≤
      Real.exp (96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hf := coarseHullVertex_moment_inputs cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have h0 := coarseHullVertex_moment_inputs cρ prior hJ s h Cstar eps L b d1 (z false) m (hg false) p h3 hC heps hepsL hm n hn none
  have hH := coarseTwoStart_pair_hellinger cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i
  have hd := coarseTwoStart_cross_displacement cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn i
  have hb := common_exp_moment_of_hellinger prior (z false)
    (coarseHullVertex cρ prior hJ s h Cstar (z i.1) n i.2).2 hf.1
    (by have := p.b_pos; positivity : 0≤25/b)
    (p.two_start_pairwise_mean_budget.trans (by norm_num))
    (by have := p.tolerance_pos; positivity : 0≤12*L)
    h0.2.2.1 hf.2.2.1 hH hθpos hθle (by linarith [p.intrinsic] : 1≤16*d1)
    (mul_nonneg (by norm_num : (0:ℝ)≤3) p.delta_nonneg)
    h0.2.2.2.1 hf.2.2.2.1 hf.2.1 hd
  have he : 6*(16*d1)+(25/b)*(12*L)+(3*coarseTrajectoryDelta J b h L Cstar)^2=
      96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2 := by ring
  rw [he] at hb
  exact hb

/-- The two starting residuals are close at the original inverse-scale covariance budget. -/
theorem coarseTwoStart_residual_difference_sq (hp : MemLp id 2 prior) :
    ‖(z true-Channel.posteriorMean prior s (z true))-
      (z false-Channel.posteriorMean prior s (z false))‖^2≤
      8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hl := (coarseAuxiliary_collision_localization cρ prior hJ s h Cstar eps L b d1 (z false) (z true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp).1
  have hl' : ‖z true-z false‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    have hmul := mul_le_mul_of_nonneg_right hθ.2 p.delta_nonneg
    linarith
  have hH0 := coarseAuxiliary_collision_hellinger cρ prior hJ s h Cstar eps L b d1 (z false) (z true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hθsq : θ^2≤1 := by nlinarith [hθ.1,hθ.2]
  have hH : squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true))≤1/b :=
    (hH0.1.trans hH0.2.1).trans ((div_le_div_of_nonneg_right hθsq
      (by have := p.b_pos; positivity)).trans p.two_start_collision_budget)
  have hsmall : 1/b≤1/2 :=
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤25) p.b_pos.le).trans
      (p.two_start_pairwise_mean_budget.trans (by norm_num))
  have hf (j : Bool) := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 (z j) m (hg j) p h3 heps hepsL
  have hm := norm_sq_testedMeanOffset_le_hellinger prior (z false) (z true) le_rfl hsmall
    (by have := p.tolerance_pos; positivity : 0≤12*L) (hf false).1 (hf true).1 hH
  have hm' : ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖^2≤96*L/b := by
    simpa only [testedMeanOffset,sub_self,Real.exp_zero,one_smul] using hm.trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl' 2
  have he : (z true-Channel.posteriorMean prior s (z true))-
      (z false-Channel.posteriorMean prior s (z false))=
      (z true-z false)-
        (Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)) := by abel
  rw [he]
  have ht := norm_sub_le (z true-z false)
    (Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false))
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hm'' : ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖^2≤96*(L/b) := by
    convert hm' using 1;ring
  calc _ ≤ 8*(coarseTrajectoryDelta J b h L Cstar)^2+192*(L/b) := by
         nlinarith only [ht2,hm'',hsq,sq_nonneg (‖z true-z false‖-
           ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖)]
       _ = _ := by ring


end SqrtDiffusion.RhoStar.ExpG

