import SqrtDiffusion.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Source-prefix Jacobian bounds with the actual time displacement

The full finite-horizon Frobenius estimate is instantiated before its absolute
quarter corollary loses u−s. The Picard-minus-Euler derivative and DP−I remain
distinct; adding the actual Euler covariance term proves the latter bound.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The original good prefix supplies the full causal Picard-minus-Euler derivative bound. -/
theorem coarseTimePerturbationJacobian_prefix (hm : m≤J) (n : ℕ)
    (hn : n≤min (m+1) J) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h n u)
      (coarsePicardPerturbationDeriv prior hJ s h n u z) z ∧
    Real.sqrt (clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z)) ≤
      (10/3)*lebesgueLog (J-1)*(u-s)*(7584*L) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hs := coarseFrobenius_start_covariance cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 heps hepsL
  have hnodes := coarseFrobenius_node_covariance cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm
  have hM : 0≤7584*L := by have := p.tolerance_pos; positivity
  have hfull : Real.sqrt (clmFrobeniusSq
      (coarsePicardPerturbationDeriv prior hJ s h n u z)) ≤
      lebesgueLog (J-1)*(u-s)*(7584*L)*
        (1+((Real.exp h-1)*(7584*L)+lebesgueLog (J-1)*h*(7584*L)*(1+Real.exp h))/
          (1-lebesgueLog (J-1)*h*(7584*L))+Real.exp h) := by
    obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
    have hmarg := p.frobenius_kappa_le_sixteenth
    simp only [Nat.add_sub_cancel] at hmarg ⊢
    exact (coarsePicardPerturbation_hasFDerivAt_frobenius_bound hJ prior hp s h z
      (m+1) p.step_pos (lebesgueLog_nonneg N) (lebesgueLog_nonneg N) hM hM
      (directCoarse_operator_bound_log (by omega : 0<N) s p.step_pos)
      (directCoarse_frobenius_bound_log (by omega : 0<N) s p.step_pos)
      hs.1 hs.2 (fun r hr a => (hnodes r (by omega) a).1)
      (fun r hr a => (hnodes r (by omega) a).2) (by linarith)
      n (hn.trans (min_le_left _ _)) u hu).2
  refine ⟨hasFDerivAt_coarsePicardPerturbation prior hJ s h hp n u z, hfull.trans ?_⟩
  have hprod : 0≤lebesgueLog (J-1)*(u-s)*(7584*L) :=
    mul_nonneg (mul_nonneg (lebesgueLog_nonneg _) (by linarith [hu.1])) hM
  calc
    _ ≤ lebesgueLog (J-1)*(u-s)*(7584*L)*(10/3) :=
      mul_le_mul_of_nonneg_left p.timeJacobian_factor_le_ten_thirds hprod
    _ = _ := by ring

/-- The full canonical Jacobian differs from identity by O(Λ(u−s)L), not merely a fixed half. -/
theorem coarseTimeJacobian_prefix (hm : m≤J) (n : ℕ)
    (hn : n≤min (m+1) J) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior hJ s h n u)
      (canonicalCoarseJacobian prior hJ s h n u z) z ∧
    Real.sqrt (clmFrobeniusSq
      (canonicalCoarseJacobian prior hJ s h n u z-ContinuousLinearMap.id ℝ _)) ≤
      6*lebesgueLog (J-1)*(u-s)*(7584*L) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hpert := (coarseTimePerturbationJacobian_prefix cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn u hu).2
  have hstart := (coarseFrobenius_start_covariance cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 heps hepsL).2
  have hM : 0≤7584*L := by have := p.tolerance_pos; positivity
  have ht0 : 0≤u-s := by linarith [hu.1]
  have ht1 : u-s≤1 := by linarith [hu.2,p.frobenius_step_le_half]
  have hexp0 : 0≤Real.exp (u-s)-1 := by linarith [Real.one_le_exp ht0]
  have heuler : Real.sqrt (clmFrobeniusSq
      ((Real.exp (u-s)-1) • Channel.posteriorCovariance prior s z)) ≤
      2*(u-s)*(7584*L) := by
    rw [sqrt_clmFrobeniusSq_smul,abs_of_nonneg hexp0]
    exact mul_le_mul (exp_sub_one_le_two_mul ht0 ht1) hstart (Real.sqrt_nonneg _) (by positivity)
  have hid : canonicalCoarseJacobian prior hJ s h n u z-ContinuousLinearMap.id ℝ _ =
      coarsePicardPerturbationDeriv prior hJ s h n u z +
        (Real.exp (u-s)-1) • Channel.posteriorCovariance prior s z := by
    unfold coarsePicardPerturbationDeriv eulerJacobian
    abel
  refine ⟨hasFDerivAt_canonicalCoarsePicard prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) n u z, ?_⟩
  rw [hid]
  have hadd (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      Real.sqrt (clmFrobeniusSq (A+B)) ≤
        Real.sqrt (clmFrobeniusSq A)+Real.sqrt (clmFrobeniusSq B) := by
    simp only [← norm_clmFlat,map_add]
    exact norm_add_le _ _
  refine (hadd _ _).trans ((add_le_add hpert heuler).trans ?_)
  have htM : 0≤(u-s)*(7584*L) := mul_nonneg ht0 hM
  have hΛ := (coarse_lebesgueLog_bounds hJ).1
  nlinarith

end SqrtDiffusion.RhoJ.ExpG

