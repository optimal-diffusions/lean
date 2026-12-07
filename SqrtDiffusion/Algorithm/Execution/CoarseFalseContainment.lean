import SqrtDiffusion.Algorithm.Execution.CoarseFalseReached
import SqrtDiffusion.Algorithm.Execution.CoarsePotentialPoints
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixProbability

/-! # Reached false decisions are contained in original, unconditioned potential events -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram Set
universe u v
variable {ι : Type u} [Fintype ι] {H : Type v} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h Cstar δ L ell : ℝ) (z : H → EuclideanSpace ℝ ι)

/-- Each potential event uses its own coordinate of the original seed law. -/
def coarsePotentialHistoryFalseEvent (k : Fin J × Posterior.HullIndex J) : Set (H × CoarseSeed J ι) :=
  (fun q : H × CoarseSeed J ι => (q.1, q.2.2 k)) ⁻¹'
    Tests.exactMomentHistoryFalseDecision prior (fun _ => s) (fun _ => Real.exp (3 * h)) z
      (fun a => coarsePotentialPoint hJ prior s h Cstar (z a) k) (fun _ => δ) (fun _ => L) J

omit ell in
theorem measurableSet_coarsePotentialHistoryFalseEvent (hz : Measurable z)
    (k : Fin J × Posterior.HullIndex J) :
    MeasurableSet (coarsePotentialHistoryFalseEvent hJ prior s h Cstar δ L z k) :=
  (Tests.measurableSet_exactMomentHistoryFalseDecision prior (fun _ => s)
    (fun _ => Real.exp (3 * h)) z _ (fun _ => δ) (fun _ => L) J measurable_const
    measurable_const hz (measurable_coarsePotentialPoint hJ prior s h Cstar hz k)
    measurable_const measurable_const).preimage
    (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd.snd))

omit [MeasurableSpace H] in
/-- The true execution event is smaller: skipped counterfactual tests need not be false. -/
theorem coarseHistoryFalseEvent_subset :
    coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z ⊆
      (fun q : H × CoarseSeed J ι => (q.1, q.2.1)) ⁻¹'
        Tests.exactMixedTimeHistoryOrderedFalseDecision prior (fun _ => s) z (fun _ => h)
          (fun _ => δ) (fun _ => L) (fun _ => ell) J ∪
      ⋃ k : Fin J × Posterior.HullIndex J, coarsePotentialHistoryFalseEvent hJ prior s h Cstar δ L z k := by
  intro q hq
  rcases (coarseHistoryFalseEvent_split hJ prior s h Cstar δ L ell z q).mp hq with hp | ha
  · exact Or.inl (coarsePrefixHistoryFalseEvent_subset prior (fun _ => s) (fun _ => h) z
      (fun _ => δ) (fun _ => L) (fun _ => ell) J hp)
  · obtain ⟨rr, hrr, r, hr, hf⟩ := ha
    obtain ⟨k, rfl⟩ := run_coarsePrecorrector_aux_mem hJ prior s h Cstar (z q.1)
      δ L ell q.2.1.1 q.2.1.2 (fun i j => q.2.2 (i, j)) hrr hr
    apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    change (_ ∧ _) ∨ (_ ∧ _) at hf
    unfold coarsePotentialHistoryFalseEvent Tests.exactMomentHistoryFalseDecision
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    unfold Tests.falseDecision
    simp only [Set.mem_ofPred_eq, one_mul]
    simpa only [coarseAuxFrobenius, div_eq_mul_inv, one_mul, mul_comm] using hf

end SqrtDiffusion.Algorithm.Execution
