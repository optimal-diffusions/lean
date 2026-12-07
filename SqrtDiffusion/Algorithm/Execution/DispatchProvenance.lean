import SqrtDiffusion.Algorithm.Execution.DispatchCap

/-! # Genuine local records, their physical traces, and original query domains -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid Set
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

/-- Exact local program provenance, with the actual ordinary per-address seed entry. -/
def DispatchAttempt.RealizedBy (z : ExactControllerValue data)
    (r : DispatchAttempt schedule shift hx0 hx1) (trace : List (ScoreEvent (Fin data.d))) : Prop :=
  match r with
  | .fine v out => Replies (exactFinePredictorProgram schedule shift hx0 hx1 v z) out trace
  | .coarse a out => Replies (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a z
      (seeds a).1.1 (seeds a).1.2 (fun i k => (seeds a).2 (i,k))) out trace

namespace DispatchBoundary
variable {schedule shift hx0 hx1}
def handoffAttempt : DispatchBoundary schedule shift hx0 hx1 → Option (DispatchAttempt schedule shift hx0 hx1)
  | .fine v _ _ out => some (.fine v out)
  | .coarse a _ _ out => some (.coarse a out)
  | _ => none
end DispatchBoundary

namespace DispatchTrace
variable {pending d result trace}
variable (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
include h

theorem handoff_mem {r : DispatchAttempt schedule shift hx0 hx1}
    (hr : result.1.handoffAttempt = some r) : r ∈ result.2 := by
  induction h with
  | completed | exhausted => simp [DispatchBoundary.handoffAttempt] at hr
  | fine | coarseReady =>
    simp only [DispatchBoundary.handoffAttempt, Option.some.injEq] at hr
    subst r
    exact List.mem_singleton_self _
  | coarseReject v vs d hb hc out t₀ result t₁ hl hp rest ih =>
    exact List.mem_cons_of_mem _ (ih hr)

theorem realized : ∀ r ∈ result.2, ∃ localTrace,
    DispatchAttempt.RealizedBy schedule shift hx0 hx1 Cstar seeds d.value r localTrace ∧ localTrace.Sublist trace := by
  induction h with
  | completed | exhausted => simp
  | fine v vs d hb hf out trace hr =>
    intro r hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨trace, hr, .refl _⟩
  | coarseReady v vs d hb hc out trace hr hp =>
    intro r hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨trace, hr, .refl _⟩
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    intro r hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨t₀, hr, List.sublist_append_left _ _⟩
    · obtain ⟨tr, htr, hs⟩ := ih r hmem
      exact ⟨tr, htr, hs.trans (List.sublist_append_right _ _)⟩

theorem query_domain (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (ha : ∀ e ∈ trace, e.2 = score e.1.variance e.1.physicalPoint) :
    ∀ e ∈ trace, e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧
      e.1.variance ∈ Icc data.delta schedule.common.T := by
  induction h with
  | completed | exhausted => simp
  | fine v vs d hb hf out trace hr =>
    intro e he
    have heq := hr.run_eq_of_answers score ha
    apply exactFinePredictor_query_domain schedule shift hx0 hx1 ⟨v,hf⟩ d.value score e.1
    rw [heq]
    exact List.mem_map_of_mem he
  | coarseReady v vs d hb hc out trace hr hp =>
    intro e he
    have heq := hr.run_eq_of_answers score ha
    apply exactCoarsePrecorrector_query_domain schedule shift hx0 hx1 Cstar _ _ _ _ _ score e
    rw [heq]
    exact he
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · have heq := hr.run_eq_of_answers score (fun e he => ha e (List.mem_append_left _ he))
      apply exactCoarsePrecorrector_query_domain schedule shift hx0 hx1 Cstar _ _ _ _ _ score e
      rw [heq]
      exact he
    · exact ih (fun e he => ha e (List.mem_append_right _ he)) e he

/-- Every real reached interval starts at the current value's unchanged source time. -/
theorem starts (z : ExactControllerValue data)
    (hstart : ExactControllerReachable schedule shift hx0 hx1 N z (.ready pending d)) :
    ∀ r ∈ result.2, ((g).intervalView r.address).left = d.time := by
  revert hstart
  induction h with
  | completed | exhausted => simp
  | fine v vs d hb hf out trace hr =>
    intro hstart r hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact (controller_pending_head_start schedule.hF_pos (by decide) A N z hstart rfl).1
  | coarseReady v vs d hb hc out trace hr hp =>
    intro hstart r hmem
    obtain rfl := List.mem_singleton.mp hmem
    simpa only [DispatchAttempt.address, testedCoarse_inclusion, ControllerState.memory] using
      (controller_pending_head_start schedule.hF_pos (by decide) A N z hstart rfl).1
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    intro hstart r hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simpa only [DispatchAttempt.address, testedCoarse_inclusion, ControllerState.memory] using
        (controller_pending_head_start schedule.hF_pos (by decide) A N z hstart rfl).1
    · obtain ⟨n, hn⟩ := hstart
      have hc' := ControllerRun.snoc (ControllerRun.snoc hn (.dispatchCoarse v vs d hb hc)) (.fail _ _ _)
      exact ih ⟨n + 1 + 1, hc'⟩ r hmem

end DispatchTrace

theorem dispatchProgram_run_query_domain (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data) :
    ∀ e ∈ (run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d)).2,
      e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧ e.1.variance ∈ Icc data.delta schedule.common.T :=
  (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds (run_replies score _)).query_domain
    schedule shift hx0 hx1 Cstar N seeds score (run_answers score _)

theorem initialDispatchProgram_handoff_left (z : ExactControllerValue data) {result trace}
    (h : Replies (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z) result trace)
    {r : DispatchAttempt schedule shift hx0 hx1} (hr : result.1.handoffAttempt = some r) :
    ((g).intervalView r.address).left = schedule.common.uMin := by
  have ht := dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds h
  exact ht.starts schedule shift hx0 hx1 Cstar N seeds z ⟨0, .nil _⟩ r
    (ht.handoff_mem schedule shift hx0 hx1 Cstar N seeds hr)

end SqrtDiffusion.Algorithm
