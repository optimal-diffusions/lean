import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryInduction

/-! # The literal original-slot starting-KL sum

Euler is counted once; every original auxiliary ordinal of every completed block
is counted once, even when its numerical point equals another point. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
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



/-- The exact finite-prefix invoice, before applying the common Q envelope. -/
theorem coarseTrajectory_prefix_kl_sum (hm : m≤J) :
    klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w))) +
      (∑ k : Fin m, ∑ a : HullIndex J,
        klDiv (Channel.posterior prior s (z w))
          (Channel.posterior prior (s+3*h)
            (coarsePotentialPoint hJ prior s h Cstar (z w) (⟨k.val,k.isLt.trans_le hm⟩,a)))) ≤
      ENNReal.ofReal ((2+8*(m:ℝ)*(J:ℝ)^2)/b) := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have he := (klDiv_le_jeffreysDiv (Channel.posterior prior s (z w))
    (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))).trans hp.2.2.2
  have hb := p.b_pos
  have hr : 0≤4/b := by positivity
  have hs (k : Fin m) : (∑ a : HullIndex J,
        klDiv (Channel.posterior prior s (z w))
          (Channel.posterior prior (s+3*h)
            (coarsePotentialPoint hJ prior s h Cstar (z w) (⟨k.val,k.isLt.trans_le hm⟩,a)))) ≤
      ENNReal.ofReal (2*(J:ℝ)^2*(4/b)) :=
    hullPosteriorKL_sum_le prior J s (s+3*h) (4/b) (z w) _ hr fun a =>
      (coarseTrajectory_prefix_slot_certificates prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
        p h3 hC heps hepsL hm ⟨k.val,k.isLt.trans_le hm⟩ k.isLt a).2.2.2
  calc _ ≤ ENNReal.ofReal (2/b) + ∑ _k : Fin m, ENNReal.ofReal (2*(J:ℝ)^2*(4/b)) :=
          add_le_add he (Finset.sum_le_sum (fun k _ => hs k))
       _ = ENNReal.ofReal (2/b + ∑ _k : Fin m, 2*(J:ℝ)^2*(4/b)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
       _ = _ := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

theorem coarseTrajectory_prefix_kl_sum_le_Q (hm : m≤J) :
    klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w))) +
      (∑ k : Fin m, ∑ a : HullIndex J,
        klDiv (Channel.posterior prior s (z w))
          (Channel.posterior prior (s+3*h)
            (coarsePotentialPoint hJ prior s h Cstar (z w) (⟨k.val,k.isLt.trans_le hm⟩,a)))) ≤
      ENNReal.ofReal (coarseTrajectoryQ J b) :=
  (coarseTrajectory_prefix_kl_sum prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm).trans
    (ENNReal.ofReal_le_ofReal (p.full_prefix_budget m hm))
end SqrtDiffusion.Algorithm.Execution
