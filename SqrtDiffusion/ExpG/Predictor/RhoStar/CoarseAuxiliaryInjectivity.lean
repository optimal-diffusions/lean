import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryInjectivity
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCoefficientStability
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartContinuationRebase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! Actual auxiliary segments are injective on the original retained good-history image.
The argument derives a perturbation secant only under a collision; no all-pairs
Lipschitz premise, convex retained domain, or intermediate good history is used. -/
noncomputable section
open MeasureTheory Set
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



/-- The actual collided auxiliary perturbations use their original coefficient scale exactly once. -/
theorem coarseAuxiliary_collision_perturbation_half (hp : MemLp id 2 prior) :
    ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true)-
      coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)‖ ≤
      (1/2:ℝ)*‖z true-z false‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hcoef := coarseTwoStart_coefficient_stable cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp k0.val hk0 a.1.1 a.1.2
  simp only [coarsePriorCoefficient] at hcoef
  rw [coarsePicardCoefficient_eq_potential prior hJ s h (z true) k0,
    coarsePicardCoefficient_eq_potential prior hJ s h (z false) k0] at hcoef
  have hscale : ‖hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^a.1.2.val)‖=
      Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^a.1.2.val := by
    cases a.2 <;> simp [hullAuxSign,Real.norm_eq_abs,
      abs_of_nonneg p.auxiliary_nonneg,abs_of_pos p.step_pos,abs_of_pos (rhoJ_pos cρ J)]
  rw [coarseAuxPerturbation_eq_coefficient,coarseAuxPerturbation_eq_coefficient,
    ←smul_sub,norm_smul,hscale]
  calc
    _ = (Cstar*h*(J:ℝ)^2)*((rhoJ cρ J)^a.1.2.val *
        ‖coarseCoefficient hJ (coarsePotentialValues hJ prior s h (z true) k0) a.1.1 a.1.2-
          coarseCoefficient hJ (coarsePotentialValues hJ prior s h (z false) k0) a.1.1 a.1.2‖) := by ring
    _ ≤ (Cstar*h*(J:ℝ)^2)*(331776*L*‖z true-z false‖) :=
      mul_le_mul_of_nonneg_left hcoef (by have := p.auxiliary_nonneg; have := p.step_pos; positivity)
    _ = (331776*Cstar*h*(J:ℝ)^2*L)*‖z true-z false‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.coefficient_auxiliary_margin (norm_nonneg _)

/-- Two original good histories with a colliding auxiliary segment have the same start.
This does not assert equality of their histories or seeds. -/
theorem coarseAuxiliary_start_eq_of_collision (hp : MemLp id 2 prior) : z false=z true := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have haux := coarseAuxiliary_collision_perturbation_half cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp
  have he : eulerMap prior s (3*h) (z true)-eulerMap prior s (3*h) (z false)=
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)-
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true) := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) (z true)+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true))-
        (eulerMap prior s (3*h) (z false)+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  have hx := norm_sub_le_norm_eulerMap_sub prior hp s (3*h) (by linarith [p.step_pos])
    (z true) (z false)
  rw [he,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,norm_sub_rev] at hx
  have hb : θ*‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true)-
      coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)‖ ≤
      (1/2:ℝ)*‖z true-z false‖ :=
    (mul_le_mul_of_nonneg_left haux hθ.1).trans
      (by nlinarith [norm_nonneg (z true-z false),hθ.2])
  have hx' : ‖z true-z false‖ ≤ θ*‖coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true)-
      coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)‖ := by
    simpa only [norm_sub_rev] using hx
  have hz : ‖z true-z false‖=0 := by linarith [norm_nonneg (z true-z false)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

omit hg hk0 hθ hcollision in
/-- Every auxiliary segment is injective on the set of certified starting points. -/
theorem coarseAuxiliarySegment_injOn_goodPrefix (hp : MemLp id 2 prior)
    (k : Fin J) (hk : k.val≤m) (a0 : HullIndex J) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Set.InjOn (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a0) t)
      {x | RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m} := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  intro x hx y hy hxy
  let w : Bool → EuclideanSpace ℝ ι := fun i => if i then y else x
  have hg' : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (w i) m := by
    intro i; cases i
    · exact hx
    · exact hy
  exact coarseAuxiliary_start_eq_of_collision cρ prior hJ s h Cstar eps L b d1 w m
    hg' p h3 hC heps hepsL hm k hk a0 t ht hxy hp

end SqrtDiffusion.RhoStar.ExpG

