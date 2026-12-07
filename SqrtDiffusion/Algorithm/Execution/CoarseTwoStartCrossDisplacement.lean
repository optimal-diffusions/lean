import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartMomentInputs
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision

/-- An actual auxiliary collision bounds the two Euler endpoints before any Lipschitz estimate. -/
theorem coarseTwoStart_euler_difference :
    ‖eulerMap prior s (3*h) (z (w true))-eulerMap prior s (3*h) (z (w false))‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
  have h0 := coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) m (hg false) p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have h1 := coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w true) m (hg true) p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have he : eulerMap prior s (3*h) (z (w true))-eulerMap prior s (3*h) (z (w false))=
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))-
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true)) := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) (z (w true))+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w true)))-
        (eulerMap prior s (3*h) (z (w false))+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z (w false))) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Every actual combined vertex has a paid displacement from the first starting Euler path. -/
theorem coarseTwoStart_cross_displacement (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    let v := coarseHullVertex prior hJ s h Cstar (z (w i.1)) n i.2
    ‖channelPosteriorPairDisplacement prior s v.1 (z (w false)) v.2‖≤
      3*coarseTrajectoryDelta J b h L Cstar := by
  have hθδ : 2*θ*coarseTrajectoryDelta J b h L Cstar≤2*coarseTrajectoryDelta J b h L Cstar := by
    nlinarith [mul_le_mul_of_nonneg_right hθ.2 p.delta_nonneg]
  have hs := (coarseAuxiliary_collision_localization prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) (w true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp).1.trans hθδ
  have he := (coarseTwoStart_euler_difference prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision).trans hθδ
  have hs' (j : Bool) : ‖z (w j)-z (w false)‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    cases j
    · simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) p.delta_nonneg
    · exact hs
  have he' (j : Bool) : ‖eulerMap prior s (3*h) (z (w j))-eulerMap prior s (3*h) (z (w false))‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    cases j
    · simpa using mul_nonneg (by norm_num : (0:ℝ)≤2) p.delta_nonneg
    · exact he
  rcases i with ⟨side,opt⟩
  have hf := coarseHullVertex_moment_inputs prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w side) m (hg side) p h3 hC heps hepsL hm n hn opt
  cases opt with
  | none =>
    simp only [coarseHullVertex,channelPosteriorPairDisplacement,sub_self,Real.exp_zero,
      sub_self,zero_smul,sub_zero]
    exact (hs' side).trans (by linarith [p.delta_nonneg])
  | some i =>
    let v := hullAuxPoint prior J s h Cstar (26/25) (z (w side))
      (coarsePriorCoefficient prior hJ s h (z (w side)) n) i
    have hid : channelPosteriorPairDisplacement prior s (s+3*h) (z (w false)) v=
        channelPosteriorPairDisplacement prior s (s+3*h) (z (w side)) v+
          (eulerMap prior s (3*h) (z (w side))-eulerMap prior s (3*h) (z (w false))) := by
      unfold channelPosteriorPairDisplacement eulerMap
      simp only [add_sub_cancel_left]
      module
    change ‖channelPosteriorPairDisplacement prior s (s+3*h) (z (w false)) v‖≤_
    rw [hid]
    have hb := (norm_add_le _ _).trans (add_le_add hf.2.2.2.2 (he' side))
    exact hb.trans_eq (by ring)

end SqrtDiffusion.Algorithm.Execution
