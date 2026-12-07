import SqrtDiffusion.Posterior.WeightedInterpolationMeasure
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryInduction

/-! The actual old family retains its per-test KL, before the 2J² index sum.
This supplies weighted interpolation costs without asserting the missing Euler-tilted radial bound. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual preceding family has per-test KL 2/b at zero and 4/b thereafter. -/
theorem coarseTrajectory_prior_family_kl (hm : m≤J) (n : ℕ) (hn : n≤m) (a : HullIndex J) :
    klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (hullTestedTime s h a)
        (hullAuxPoint prior J s h Cstar (26/25) (z w)
          (coarsePriorCoefficient prior hJ s h (z w) n) a))≤
      ENNReal.ofReal (if n=0 then 2/b else 4/b) := by
  cases n with
  | zero =>
    have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 heps hepsL
    have hk := (klDiv_le_jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))).trans hp.2.2.2
    have he : hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) 0) a=coarseTrajectoryEuler prior s h (z w) :=
      hullAuxPoint_zero prior s h Cstar (z w) a
    simpa only [he,hullTestedTime,ite_true] using hk
  | succ n =>
    let k : Fin J := ⟨n,by omega⟩
    have hk := (coarseTrajectory_prefix_slot_certificates prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm k (by dsimp [k]; omega) a).2.2.2
    have he : hullAuxPoint prior J s h Cstar (26/25) (z w)
        (coarsePriorCoefficient prior hJ s h (z w) (n+1)) a=
        coarsePotentialPoint hJ prior s h Cstar (z w) (k,a) := by
      rw [coarsePotentialPoint_source,←coarsePicardCoefficient_eq_potential prior hJ s h (z w) k]
      rfl
    simpa only [he,hullTestedTime,Nat.succ_ne_zero,ite_false] using hk

/-- Weighted old-family KL keeps the actual coefficient mass, with no cardinality loss. -/
theorem coarseTrajectory_prior_weighted_kl (hm : m≤J) (n : ℕ) (hn : n≤m)
    (α : HullIndex J → ℝ) (hα : ∀ a, 0≤α a) :
    (∑ a, α a*(klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (hullTestedTime s h a)
        (hullAuxPoint prior J s h Cstar (26/25) (z w)
          (coarsePriorCoefficient prior hJ s h (z w) n) a))).toReal)≤
      (if n=0 then 2/b else 4/b)*(∑ a, α a) := by
  have hrate : 0≤(if n=0 then 2/b else 4/b) := by
    split <;> have := p.b_pos <;> positivity
  calc
    _ ≤ ∑ a, α a*(if n=0 then 2/b else 4/b) := by
      apply Finset.sum_le_sum
      intro a _
      have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (coarseTrajectory_prior_family_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
          p h3 hC heps hepsL hm n hn a)
      rw [ENNReal.toReal_ofReal hrate] at hk
      exact mul_le_mul_of_nonneg_left hk (hα a)
    _ = _ := by rw [←Finset.sum_mul]; ring

/-- Genuine old-family log-deficit integration retains the per-test budget. -/
theorem coarseTrajectory_prior_partition_weighted (hm : m≤J) (n : ℕ) (hn : n≤m)
    (σ : HullIndex J → ℂ) (K : ℝ) (hK : 0≤K) (hre : ∀ a, 0≤(σ a).re)
    (him : ∀ a, |(σ a).im|≤K*(σ a).re) (hcap : 2*∑ a, (σ a).re≤1) :
    ‖partition (Channel.posterior prior s (z w))
        (interpolationWeight Finset.univ σ (fun a => llr
          (Channel.posterior prior (hullTestedTime s h a)
            (hullAuxPoint prior J s h Cstar (26/25) (z w)
              (coarsePriorCoefficient prior hJ s h (z w) n) a))
          (Channel.posterior prior s (z w))))-1‖≤
      (2*interpolationRemainderConstant K+1+K)*
        ((if n=0 then 2/b else 4/b)*(∑ a, (σ a).re)) := by
  let ν := fun a => Channel.posterior prior (hullTestedTime s h a)
    (hullAuxPoint prior J s h Cstar (26/25) (z w)
      (coarsePriorCoefficient prior hJ s h (z w) n) a)
  have hf (a) : klDiv (Channel.posterior prior s (z w)) (ν a)≠∞ :=
    (lt_of_le_of_lt (coarseTrajectory_prior_family_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn a) ENNReal.ofReal_lt_top).ne
  have hb := norm_partition_interpolationWeight_sub_one_le_weighted_kl Finset.univ ν
    (fun a _ => posterior_absolutelyContinuous_posterior prior _ _ _ _)
    (fun a _ => hf a) σ K hK (fun a _ => hre a) (fun a _ => him a) hcap
  have hk := coarseTrajectory_prior_weighted_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm n hn (fun a => (σ a).re) hre
  have hconst : 0≤2*interpolationRemainderConstant K+1+K := by
    have := interpolationPartitionConstant_nonneg hK
    unfold interpolationPartitionConstant interpolationRemainderConstant at *
    positivity
  exact hb.trans (mul_le_mul_of_nonneg_left hk hconst)

/-- The literal actual ellipse weights preserve their total mass, not the number of vertices. -/
theorem coarseTrajectory_prior_ellipse_weighted_kl (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    (∑ a, (hullWeightsAt J s h Cstar (26/25) q u a).re*
      (klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (hullTestedTime s h a)
          (hullAuxPoint prior J s h Cstar (26/25) (z w)
            (coarsePriorCoefficient prior hJ s h (z w) n) a))).toReal)≤
      (if n=0 then 2/b else 4/b)*(hullTotalWeight s h u).re := by
  obtain ⟨_,_,hs,hσ⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have he : (∑ a, (hullWeightsAt J s h Cstar (26/25) q u a).re)=(hullTotalWeight s h u).re := by
    rw [←Complex.re_sum,hs]
  simpa only [he] using coarseTrajectory_prior_weighted_kl prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
    (fun a => (hullWeightsAt J s h Cstar (26/25) q u a).re) hσ.re_nonneg

end SqrtDiffusion.Algorithm.Execution
