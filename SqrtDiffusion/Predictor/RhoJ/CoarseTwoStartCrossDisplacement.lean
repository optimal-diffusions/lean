import SqrtDiffusion.Posterior.CloseStartControl
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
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
include hg p h3 hC heps hepsL hm hk0 hθ hcollision

/-- An actual auxiliary collision bounds the two Euler endpoints before any Lipschitz estimate. -/
theorem coarseTwoStart_euler_difference :
    ‖eulerMap prior s (3*h) (z true)-eulerMap prior s (3*h) (z false)‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
  have h0 := coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 (z false) m (hg false) p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have h1 := coarseAuxPerturbation_prefix_smul_norm cρ prior hJ s h Cstar eps L b d1 (z true) m (hg true) p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have he : eulerMap prior s (3*h) (z true)-eulerMap prior s (3*h) (z false)=
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)-
      θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true) := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) (z true)+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z true))-
        (eulerMap prior s (3*h) (z false)+θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k0,a) (z false)) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

omit hk0 hθ hcollision in
/-- Cross-displacement from the three derived close-start control facts. -/
theorem coarseTwoStart_cross_displacement_of_control
    (hctrl : CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar)
      (z false) (z true)) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    let v := coarseHullVertex cρ prior hJ s h Cstar (z i.1) n i.2
    ‖channelPosteriorPairDisplacement prior s v.1 (z false) v.2‖≤
      3*coarseTrajectoryDelta J b h L Cstar := by
  have hs := hctrl.starting_distance
  have he := hctrl.euler_distance
  have hs' (j : Bool) : ‖z j-z false‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    cases j
    · simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) p.delta_nonneg
    · exact hs
  have he' (j : Bool) : ‖eulerMap prior s (3*h) (z j)-eulerMap prior s (3*h) (z false)‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    cases j
    · simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) p.delta_nonneg
    · exact he
  rcases i with ⟨side,opt⟩
  have hf := coarseHullVertex_moment_inputs cρ prior hJ s h Cstar eps L b d1 (z side) m (hg side) p h3 hC heps hepsL hm n hn opt
  cases opt with
  | none =>
    simp only [coarseHullVertex,channelPosteriorPairDisplacement,sub_self,Real.exp_zero,
      sub_self,zero_smul,sub_zero]
    exact (hs' side).trans (by linarith [p.delta_nonneg])
  | some i =>
    let v := hullAuxPoint prior J s h Cstar (rhoJ cρ J) (z side)
      (coarsePriorCoefficient prior hJ s h (z side) n) i
    have hid : channelPosteriorPairDisplacement prior s (s+3*h) (z false) v=
        channelPosteriorPairDisplacement prior s (s+3*h) (z side) v+
          (eulerMap prior s (3*h) (z side)-eulerMap prior s (3*h) (z false)) := by
      unfold channelPosteriorPairDisplacement eulerMap
      simp only [add_sub_cancel_left]
      module
    change ‖channelPosteriorPairDisplacement prior s (s+3*h) (z false) v‖≤_
    rw [hid]
    have hb := (norm_add_le _ _).trans (add_le_add hf.2.2.2.2 (he' side))
    exact hb.trans_eq (by ring)

/-- Historical collisions produce the same internal geometry package. -/
theorem coarseTwoStart_control_of_collision (hp : MemLp id 2 prior) :
    CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar)
      (z false) (z true) := by
  have hθδ : 2*θ*coarseTrajectoryDelta J b h L Cstar ≤
      2*coarseTrajectoryDelta J b h L Cstar := by
    nlinarith [mul_le_mul_of_nonneg_right hθ.2 p.delta_nonneg]
  have hstart := (coarseAuxiliary_collision_localization cρ prior hJ s h Cstar eps L b d1
    (z false) (z true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp).1.trans hθδ
  have heuler := (coarseTwoStart_euler_difference cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision).trans hθδ
  have hctrl : CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar)
      (z false) (z true) :=
    ⟨coarseTwoStart_initial_hellinger_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision, hstart, heuler⟩
  exact hctrl

/-- Every actual combined vertex has a paid displacement from the first starting Euler path. -/
theorem coarseTwoStart_cross_displacement (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    let v := coarseHullVertex cρ prior hJ s h Cstar (z i.1) n i.2
    ‖channelPosteriorPairDisplacement prior s v.1 (z false) v.2‖≤
      3*coarseTrajectoryDelta J b h L Cstar := by
  exact coarseTwoStart_cross_displacement_of_control cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm
    (coarseTwoStart_control_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp) n hn i

end SqrtDiffusion.RhoJ
