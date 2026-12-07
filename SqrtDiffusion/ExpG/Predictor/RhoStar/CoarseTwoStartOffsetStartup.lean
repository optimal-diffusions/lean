import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The exact startup join is handled separately from ellipses that exclude it -/
noncomputable section
open MeasureTheory Set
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
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam

theorem coarseTwoStart_startup_partition_control :
    ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)-1‖≤
        12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) ∧
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b))≤1/2 ∧
      1/2≤‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ : HullCoefficients (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) 0 0 := by
    rw [coarseTwoStart_hullWeights_startup]
    refine { re_nonneg := ?_,im_le := ?_,mass := ?_,c_le := ?_ } <;> norm_num
  have hw := twoStartHullWeight_sector hσ hlam
  have hb := norm_twoPointPartition_sub_one_le_twelve_sqrt_card_mul
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2) (false,none) (25/b)
    (fun i => coarseTwoStart_pair_hellinger cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1) (fun i => (hw i).2)
  have hb' : ‖coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)-1‖≤
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) := by
    simpa only [coarseTwoStartHullPartition,card_coarseTwoStartFamily,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hb
  have hs := p.two_start_hull_normalization_budget
  refine ⟨hb',hs,?_⟩
  have ht := norm_sub_le
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ))
    (coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)-1)
  simp only [sub_sub_cancel,norm_one] at ht
  linarith

/-- At startup the restored relative partition is exactly one, not merely bounded away from zero. -/
theorem coarseTwoStart_offset_startup :
    coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)=1 ∧
      Integrable (coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ))
        (Channel.posterior prior s (z false)) ∧
      (∫ y, coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y
        ∂Channel.posterior prior s (z false))=1 ∧
      coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ)=
        coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hZ := (coarseTwoStart_startup_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam).2.2
  have hnz : coarseTwoStartHullPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)≠0 := by
    intro h0;rw [h0,norm_zero] at hZ;norm_num at hZ
  have hmass := integral_twoPointNormalizedDensity_eq_one
    (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) lam)
    (coarseTwoStartDensity cρ prior hJ s h Cstar z n) hnz
  have he : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)=1 := by
    unfold coarseTwoStartOffsetPartition
    rw [coarseTwoStart_offset_weight_startup]
    exact hmass
  have hne : coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)≠0 := by rw [he];norm_num
  refine ⟨he,integrable_normalizedDensity (integrable_of_partition_ne_zero hne),
    integral_normalizedDensity hne,?_⟩
  funext y
  change coarseTwoStartOffsetWeight cρ prior hJ s h Cstar z n q lam (s:ℂ) y /
    coarseTwoStartOffsetPartition cρ prior hJ s h Cstar z n q lam (s:ℂ)=_
  rw [he,coarseTwoStart_offset_weight_startup,div_one]


/-- The startup join has the same genuine absolute-mixture certificate. -/
theorem coarseTwoStart_startup_absolute_domination :
    AbsoluteHullDomination (Channel.posterior prior s (z false)) Finset.univ
      (coarseTwoStartDensity cρ prior hJ s h Cstar z n)
      (fun i => (twoStartHullWeight (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) lam i).re) 2
      (coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam (s:ℂ)) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStartDensity_control cρ prior hJ s h Cstar z n
  have hσ : HullCoefficients (hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)) 0 0 := by
    rw [coarseTwoStart_hullWeights_startup]
    refine { re_nonneg := ?_,im_le := ?_,mass := ?_,c_le := ?_ } <;> norm_num
  have hw := twoStartHullWeight_sector hσ hlam
  have hZ := (coarseTwoStart_startup_partition_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam).2.2
  refine { measurable := (measurable_twoPointWeight _ _ (fun i => (hd i).1)).div_const _
           psi_measurable := fun i _ => (hd i).1
           psi_nonneg := fun i _ y => (hd i).2.2.1 y |>.le
           psi_integral := fun i _ => (hd i).2.2.2.1
           alpha_nonneg := fun i _ => (hw i).1
           alpha_sum := (re_sum_eq_one_of_sum_eq_one _ (sum_twoStartHullWeight _ _)).le
           one_le_C₁ := by norm_num
           dom_abs := Filter.Eventually.of_forall ?_ }
  exact twoPointNormalizedDensity_norm_domination _ _ (sum_twoStartHullWeight _ _)
    (fun i => (hw i).1) (fun i => (hd i).2.2.1) hZ

/-- The zero-offset startup join retains the full positive (ϑ/5) moment exponent. -/
theorem coarseTwoStart_offset_startup_exp_moment (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y‖*
      Real.exp (((ϑ/5))*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y‖*
      Real.exp (((ϑ/5))*coarseTwoStartStatistic prior s z lam y)
      ∂Channel.posterior prior s (z false))≤4*Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseTwoStart_startup_absolute_domination cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam (s:ℂ) hp
  have hz : Predictor.hullEulerOffset s h (s:ℂ)=0 := by
    simp [Predictor.hullEulerOffset,hullScale]
  have hc : 8*‖Predictor.hullEulerOffset s h (s:ℂ)‖*coarseTwoStartOffsetBudget J d1≤(ϑ/5) := by
    rw [hz,norm_zero]; simp only [mul_zero, zero_mul]; positivity
  have hs : 16*2*(‖Predictor.hullEulerOffset s h (s:ℂ)‖*coarseTwoStartOffsetBudget J d1/((ϑ/5)))≤1/2 := by
    rw [hz,norm_zero];norm_num
  have he : ((ϑ/5):ℝ)+‖Predictor.hullEulerOffset s h (s:ℂ)‖≤(ϑ/5) := by
    rw [hz,norm_zero,add_zero]
  have hstart := coarseTwoStart_offset_startup cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have h1 : (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y
      ∂Channel.posterior prior s (z false))=1 := by
    rw [←hstart.2.2.2];exact hstart.2.2.1
  unfold coarseTwoStartOffsetDensity coarseTwoStartOffsetWeight
  simpa only [show (2:ℝ)*2=4 by norm_num] using absolute_tilted_exp_moment hd ht hc hs h1 he

end SqrtDiffusion.RhoStar.ExpG

