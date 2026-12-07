import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistoryBounds

/-! # Full original-slot KL invoice on the retained unnormalized record law

Lossless recovery transfers history predicates without an extra measurability
premise on KL; the actual raw base-point identities are proved separately. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (m : ℕ) (A : Set H) (μ : Measure H)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
include hz h0 h1 hgs

theorem coarseTrajectoryLaw_history_ae (hA : MeasurableSet A) (P : H → Prop)
    (hp : ∀ w∈coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A, P w) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A μ, P r.1 := by
  have hh : ∀ᵐ w ∂μ.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A), P w := by
    filter_upwards [ae_restrict_mem (measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A hz h0 h1 hgs hA)] with w hw
    exact hp w hw
  rw [← coarseTrajectoryLaw_recover prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A hz h0 h1 hgs μ] at hh
  exact ae_of_ae_map measurable_fst.aemeasurable hh

theorem coarseTrajectoryLaw_raw_points (hA : MeasurableSet A) (hm : m≤J) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A μ,
      ∀ k : Fin m, ∀ a : HullIndex J,
        (coarseAuxBaseEvent k.val (coarseAuxOrdinal J a).val r).1.point =
          coarsePotentialPoint hJ prior s h Cstar (z r.1) (⟨k.val,k.isLt.trans_le hm⟩,a) := by
  apply coarseTrajectoryLaw_ae prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A hz h0 h1 hgs μ hA
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_eq_fun (measurable_coarseAuxBasePoint k.val (coarseAuxOrdinal J a).val)
      (measurable_coarsePotentialPoint hJ prior s h Cstar (hz.comp measurable_fst) (⟨k.val,k.isLt.trans_le hm⟩,a))
  · intro w hw k a
    have hc := (hw.2.2.2.2.2 ⟨k.val,k.isLt.trans_le hm⟩ k.isLt (coarseAuxOrdinal J a)).1
    have hr := coarseAuxCertifiedSlot_reach prior s h eps L (z w) k.val (coarseAuxOrdinal J a).val _ hc
    simpa only [Equiv.symm_apply_apply, coarseEulerRecord, coarseScoreRecord] using
      coarseAuxBaseEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs ⟨k.val,k.isLt.trans_le hm⟩ (coarseAuxOrdinal J a) w hr

/-- Euler once and all 2mJ² retained raw nominal slots, even if numerical points repeat. -/
theorem coarseTrajectoryLaw_kl_sum (hA : MeasurableSet A)
    (p : CoarseTrajectoryScale J b d1 h L Cstar) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
    (heps : 0<eps) (hepsL : eps≤L) (hm : m≤J) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs m A μ,
      klDiv (Channel.posterior prior s (z r.1))
          (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z r.1))) +
        (∑ k : Fin m, ∑ a : HullIndex J,
          klDiv (Channel.posterior prior s (z r.1))
            (Channel.posterior prior (s+3*h) (coarseAuxBaseEvent k.val (coarseAuxOrdinal J a).val r).1.point)) ≤
        ENNReal.ofReal ((2+8*(m:ℝ)*(J:ℝ)^2)/b) := by
  have hk := coarseTrajectoryLaw_history_ae prior hJ s h Cstar eps L b d1 z g0 g1 gs m A μ hz h0 h1 hgs hA
    (fun w => klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w))) +
      (∑ k : Fin m, ∑ a : HullIndex J, klDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (⟨k.val,k.isLt.trans_le hm⟩,a)))) ≤
      ENNReal.ofReal ((2+8*(m:ℝ)*(J:ℝ)^2)/b))
    (fun w hw => coarseTrajectory_prefix_kl_sum prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hw.2 p h3 hC heps hepsL hm)
  filter_upwards [hk,coarseTrajectoryLaw_raw_points prior hJ s h Cstar eps L b d1 z g0 g1 gs m A μ hz h0 h1 hgs hA hm] with r hr hp
  simpa only [hp] using hr
end SqrtDiffusion.Algorithm.Execution
