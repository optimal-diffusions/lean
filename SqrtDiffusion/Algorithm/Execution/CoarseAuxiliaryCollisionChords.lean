import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryCollision

/-! # Actual auxiliary collisions supply real posterior chords and mean secants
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



theorem coarseAuxiliary_collision_start_hellinger :
    squaredHellinger (Channel.posterior prior s (z w₀)) (Channel.posterior prior s (z w₁))≤1/16 := by
  have hs := coarseAuxiliary_collision_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  exact (hs.1.trans (hs.2.1.trans hs.2.2)).trans (by norm_num)

theorem coarseAuxiliary_collision_start_chord (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s ((1-lam) • z w₀+lam • z w₁)))≤24*L := by
  exact (posterior_chord_covariance_le_two prior s (z w₀) (z w₁)
    (by have := p.tolerance_pos; positivity) (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ m hg₀ p h3 heps hepsL).1 (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w₁ m hg₁ p h3 heps hepsL).1
    (coarseAuxiliary_collision_start_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision) lam hlam).trans_eq (by ring)

theorem coarseAuxiliary_collision_start_secant (hp : MemLp id 2 prior) :
    ‖Channel.posteriorMean prior s (z w₁)-Channel.posteriorMean prior s (z w₀)‖≤24*L*‖z w₁-z w₀‖ := by
  exact (posterior_mean_secant_le_two prior hp s (z w₀) (z w₁)
    (by have := p.tolerance_pos; positivity) (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ m hg₀ p h3 heps hepsL).1 (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w₁ m hg₁ p h3 heps hepsL).1
    (coarseAuxiliary_collision_start_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision)).trans_eq (by ring)

theorem coarseAuxiliary_collision_node_hellinger (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    squaredHellinger
      (Channel.posterior prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₀)))
      (Channel.posterior prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₁)))≤1/16 := by
  have hs := coarseAuxiliary_collision_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hsmall := hs.1.trans (hs.2.1.trans hs.2.2)
  exact squaredHellinger_le_one_sixteenth_of_two_own_start _ _ _ _
    (coarseInjectivity_node_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ m hg₀ p h3 hC heps hepsL hm n hn ij)
    (coarseInjectivity_node_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₁ m hg₁ p h3 hC heps hepsL hm n hn ij)
    hsmall (two_own_start_guard_of_one_144 (p.injectivity_own_start_budget (by linarith)) (by norm_num))

theorem coarseAuxiliary_collision_node_chord (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J)
    (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (directCoarseNode hJ s h ij)
      ((1-lam) • canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₀)+
        lam • canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₁))))≤15168*L := by
  exact (posterior_chord_covariance_le_two prior (directCoarseNode hJ s h ij) _ _
    (by have := p.tolerance_pos; positivity) (coarseInjectivity_node_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ m hg₀ p h3 hC heps hepsL hm n hn ij) (coarseInjectivity_node_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w₁ m hg₁ p h3 hC heps hepsL hm n hn ij)
    (coarseAuxiliary_collision_node_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn ij) lam hlam).trans_eq (by ring)

theorem coarseAuxiliary_collision_node_secant (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    ‖Channel.posteriorMean prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₁))-
      Channel.posteriorMean prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₀))‖≤
    15168*L*‖canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₁)-
      canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w₀)‖ := by
  exact (posterior_mean_secant_le_two prior hp (directCoarseNode hJ s h ij) _ _
    (by have := p.tolerance_pos; positivity) (coarseInjectivity_node_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ m hg₀ p h3 hC heps hepsL hm n hn ij) (coarseInjectivity_node_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w₁ m hg₁ p h3 hC heps hepsL hm n hn ij)
    (coarseAuxiliary_collision_node_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w₀ w₁ m hg₀ hg₁ p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn ij)).trans_eq (by ring)

end SqrtDiffusion.Algorithm.Execution
