import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual auxiliary collisions give finite divergence and starting-point localization
Only two endpoint histories are assumed good; intermediate starts are not tested. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)
variable {H : Type*} (eps L b d1 : ℝ)
variable (z₀ z₁ : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg₀ : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z₀ m)
variable (hg₁ : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z₁ m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ z₀=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ z₁)
include hg₀ hg₁ p h3 hC heps hepsL hm hk0 hθ hcollision


/-- Explicit theta-square payment and the original unhalved Hellinger convention. -/
theorem coarseAuxiliary_collision_hellinger :
    squaredHellinger (Channel.posterior prior s z₀) (Channel.posterior prior s z₁)≤
      (θ*coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1) ∧
    (θ*coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1)≤θ^2/(3*b^2) ∧
    θ^2/(3*b^2)≤1/144 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  refine ⟨posterior_squaredHellinger_le_of_euler_collision prior s (3*h) (by linarith [p.step_pos])
    z₀ z₁ _ _ (θ*coarseTrajectoryDelta J b h L Cstar)
    (coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 z₀ m hg₀ p h3 hC heps hepsL hm k0 hk0 a hθ.1)
    (coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 z₁ m hg₁ p h3 hC heps hepsL hm k0 hk0 a hθ.1) hcollision, ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left p.auxiliary_collision_budget (sq_nonneg θ) using 1 <;> ring
  · exact (div_le_div_of_nonneg_right (by nlinarith [hθ.1,hθ.2] : θ^2≤1)
      (by have := p.b_pos; positivity)).trans p.auxiliary_collision_small

/-- Collision localization for the two actual starts and their starting posterior means. -/
theorem coarseAuxiliary_collision_localization (hp : MemLp id 2 prior) :
    ‖z₁-z₀‖≤2*θ*coarseTrajectoryDelta J b h L Cstar ∧
    (Real.exp (3*h)-1)*‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hx := coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 z₀ m hg₀ p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have hy := coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 z₁ m hg₁ p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have he : eulerMap prior s (3*h) z₁-eulerMap prior s (3*h) z₀=
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z₀-
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z₁ := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) z₁+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z₁)-
        (eulerMap prior s (3*h) z₀+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) z₀) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  have hb : ‖eulerMap prior s (3*h) z₁-eulerMap prior s (3*h) z₀‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨(norm_sub_le_norm_eulerMap_sub prior hp s (3*h) (by linarith [p.step_pos]) _ _).trans hb, ?_⟩
  apply le_trans ?_ hb
  let d := z₁-z₀
  let v := Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀
  have he' : eulerMap prior s (3*h) z₁-eulerMap prior s (3*h) z₀=d+(Real.exp (3*h)-1) • v := by
    dsimp [d,v,eulerMap]
    module
  have hn := inner_posteriorMean_sub_nonneg prior hp s z₁ z₀
  have hi := real_inner_le_norm (d+(Real.exp (3*h)-1) • v) v
  rw [inner_add_left,inner_smul_left,real_inner_self_eq_norm_sq] at hi
  simp only [conj_trivial] at hi
  rw [he']
  change (Real.exp (3*h)-1)*‖v‖≤_
  change 0≤⟪v,d⟫ at hn
  rw [real_inner_comm] at hn
  by_cases hv : ‖v‖=0
  · rw [hv,mul_zero]; positivity
  · have hvp := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    nlinarith

end SqrtDiffusion.RhoStar.ExpG

