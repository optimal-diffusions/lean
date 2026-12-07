import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The exact startup join is handled separately from ellipses that exclude it -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem coarseTwoStart_hullWeights_startup (s h Cstar : ℝ) (q : Fin J) :
    hullWeightsAt J s h Cstar (rhoJ cρ J) q (s:ℂ)=fun _ => 0 := by
  funext i
  simp [hullWeightsAt,directHullWeight,Predictor.hullTotalWeight,hullScale]

theorem coarseTwoStart_offset_weight_startup (hJ : 2≤J) (s h Cstar : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (lam : ℝ) :
    coarseTwoStartOffsetWeight cρ prior hJ s h Cstar x n q lam (s:ℂ)=
      coarseTwoStartHullDensity cρ prior hJ s h Cstar x n q lam (s:ℂ) := by
  funext y
  simp [coarseTwoStartOffsetWeight,coarseTwoStart_offset_exponent_startup]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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

/-- The zero-offset startup join retains the full positive 1/160 moment exponent. -/
theorem coarseTwoStart_offset_startup_exp_moment (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y‖*
      Real.exp ((1/160)*coarseTwoStartStatistic prior s z lam y))
      (Channel.posterior prior s (z false)) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y‖*
      Real.exp ((1/160)*coarseTwoStartStatistic prior s z lam y)
      ∂Channel.posterior prior s (z false))≤4*Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hd := coarseTwoStart_startup_absolute_domination cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have ht := coarseTwoStart_offset_tiltedMoments cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam (s:ℂ) hp
  have hz : Predictor.hullEulerOffset s h (s:ℂ)=0 := by
    simp [Predictor.hullEulerOffset,hullScale]
  have hc : 8*‖Predictor.hullEulerOffset s h (s:ℂ)‖*coarseTwoStartOffsetBudget J d1≤1/160 := by
    rw [hz,norm_zero];norm_num
  have hs : 16*2*(‖Predictor.hullEulerOffset s h (s:ℂ)‖*coarseTwoStartOffsetBudget J d1/(1/160))≤1/2 := by
    rw [hz,norm_zero];norm_num
  have he : (1/160:ℝ)+‖Predictor.hullEulerOffset s h (s:ℂ)‖≤1/160 := by
    rw [hz,norm_zero,add_zero]
  have hstart := coarseTwoStart_offset_startup cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have h1 : (∫ y, coarseTwoStartHullDensity cρ prior hJ s h Cstar z n q lam (s:ℂ) y
      ∂Channel.posterior prior s (z false))=1 := by
    rw [←hstart.2.2.2];exact hstart.2.2.1
  unfold coarseTwoStartOffsetDensity coarseTwoStartOffsetWeight
  simpa only [show (2:ℝ)*2=4 by norm_num] using absolute_tilted_exp_moment hd ht hc hs h1 he

end SqrtDiffusion.RhoStar
