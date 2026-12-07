import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegment

/-! # Actual auxiliary collisions give finite divergence and starting-point localization
Only two endpoint histories are assumed good; intermediate starts are not tested. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)
variable {H : Type*} (eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w₀ w₁ : H) (m : ℕ)
variable (hg₀ : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w₀) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w₀))
variable (hg₁ : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w₁) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w₁))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z w₀)=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z w₁))
include hg₀ hg₁ p h3 hC heps hepsL hm hk0 hθ hcollision


omit hg₀ hg₁ p h3 hC heps hepsL hm hk0 hθ in
/-- The original theta and look-ahead exponential remain explicit. -/
theorem coarseAuxiliary_collision_identity :
    (z w₁-z w₀)+(Real.exp (3*h)-1) •
      (Channel.posteriorMean prior s (z w₁)-Channel.posteriorMean prior s (z w₀))=
    -θ • (coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₁)-
      coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₀)) := by
  have he : (z w₁-z w₀)+(Real.exp (3*h)-1) •
      (Channel.posteriorMean prior s (z w₁)-Channel.posteriorMean prior s (z w₀))+
      θ • (coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₁)-
        coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₀))=0 := by
    calc _ = coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z w₁)-
          coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z w₀) := by
            unfold coarseAuxiliarySegment eulerMap
            module
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left he

/-- Actual finite equal-time Jeffreys precedes the Hellinger consequence. -/
theorem coarseAuxiliary_collision_jeffreys :
    jeffreysDiv (Channel.posterior prior s (z w₀)) (Channel.posterior prior s (z w₁))≠⊤ ∧
    (jeffreysDiv (Channel.posterior prior s (z w₀)) (Channel.posterior prior s (z w₁))).toReal≤
      (θ*coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1) := by
  refine ⟨Tests.jeffreys_equalTime_ne_top prior s (z w₀) (z w₁), ?_⟩
  exact posterior_jeffreys_le_of_euler_collision prior s (3*h) (by linarith [p.step_pos])
    (z w₀) (z w₁) _ _ (θ*coarseTrajectoryDelta J b h L Cstar)
    (coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w₀ m hg₀ p h3 hC heps hepsL hm k0 hk0 a hθ.1)
    (coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w₁ m hg₁ p h3 hC heps hepsL hm k0 hk0 a hθ.1) hcollision

/-- Explicit theta-square payment and the original unhalved Hellinger convention. -/
theorem coarseAuxiliary_collision_hellinger :
    squaredHellinger (Channel.posterior prior s (z w₀)) (Channel.posterior prior s (z w₁))≤
      (θ*coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1) ∧
    (θ*coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1)≤θ^2/(3*b^2) ∧
    θ^2/(3*b^2)≤1/144 := by
  refine ⟨posterior_squaredHellinger_le_of_euler_collision prior s (3*h) (by linarith [p.step_pos])
    (z w₀) (z w₁) _ _ (θ*coarseTrajectoryDelta J b h L Cstar)
    (coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w₀ m hg₀ p h3 hC heps hepsL hm k0 hk0 a hθ.1)
    (coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w₁ m hg₁ p h3 hC heps hepsL hm k0 hk0 a hθ.1) hcollision, ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left p.auxiliary_collision_budget (sq_nonneg θ) using 1 <;> ring
  · exact (div_le_div_of_nonneg_right (by nlinarith [hθ.1,hθ.2] : θ^2≤1)
      (by have := p.b_pos; positivity)).trans p.auxiliary_collision_small

/-- Collision localization for the two actual starts and their starting posterior means. -/
theorem coarseAuxiliary_collision_localization (hp : MemLp id 2 prior) :
    ‖z w₁-z w₀‖≤2*θ*coarseTrajectoryDelta J b h L Cstar ∧
    (Real.exp (3*h)-1)*‖Channel.posteriorMean prior s (z w₁)-Channel.posteriorMean prior s (z w₀)‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
  have hx := coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w₀ m hg₀ p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have hy := coarseAuxPerturbation_prefix_smul_norm prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w₁ m hg₁ p h3 hC heps hepsL hm k0 hk0 a hθ.1
  have he : eulerMap prior s (3*h) (z w₁)-eulerMap prior s (3*h) (z w₀)=
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₀)-
      θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₁) := by
    unfold coarseAuxiliarySegment at hcollision
    apply sub_eq_zero.mp
    calc _ = (eulerMap prior s (3*h) (z w₁)+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₁))-
        (eulerMap prior s (3*h) (z w₀)+θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w₀)) := by abel
         _ = 0 := sub_eq_zero.mpr hcollision.symm
  have hb : ‖eulerMap prior s (3*h) (z w₁)-eulerMap prior s (3*h) (z w₀)‖≤
      2*θ*coarseTrajectoryDelta J b h L Cstar := by
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨(norm_sub_le_norm_eulerMap_sub prior hp s (3*h) (by linarith [p.step_pos]) _ _).trans hb, ?_⟩
  apply le_trans ?_ hb
  let d := z w₁-z w₀
  let v := Channel.posteriorMean prior s (z w₁)-Channel.posteriorMean prior s (z w₀)
  have he' : eulerMap prior s (3*h) (z w₁)-eulerMap prior s (3*h) (z w₀)=d+(Real.exp (3*h)-1) • v := by
    dsimp [d,v,eulerMap]
    module
  have hn := inner_posteriorMean_sub_nonneg prior hp s (z w₁) (z w₀)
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

end SqrtDiffusion.Algorithm.Execution
