import SqrtDiffusion.Algorithm.ReservationChronology

/-! # Deterministic cap-prefix consistency

A lower-cap trace is reproduced with exactly the same replies and raw states
at a larger cap until its first refusal. No probabilistic coupling is assumed.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}
variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N M : ℕ)

namespace ControllerState

def isExhausted : g.ControllerState f m X → Prop
  | .exhausted _ _ _ => True
  | _ => False

theorem exhausted_terminal {s : g.ControllerState f m X} (h : s.isExhausted) : s.isTerminal := by
  cases s <;> simp_all [isExhausted, isTerminal]

end ControllerState

theorem ControllerStep.cap_mono (hNM : N ≤ M) {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (ht : ¬t.isExhausted) :
    g.ControllerStep hf hm A M s t := by
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases h with
  | finish d => exact .finish d
  | refuse => exact False.elim (ht trivial)
  | dispatchCoarse v vs d hb hc => exact .dispatchCoarse v vs d (hb.trans hNM') hc
  | dispatchFine v vs d hb hc => exact .dispatchFine v vs d (hb.trans hNM') hc
  | fail a vs d => exact .fail a vs d
  | coarseSample a vs d z => exact .coarseSample a vs d z
  | fineSample v vs d z => exact .fineSample v vs d z

theorem ControllerRun.cap_mono (hNM : N ≤ M) {s t : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N s n t) (ht : ¬t.isExhausted) :
    g.ControllerRun hf hm A M s n t := by
  induction h with
  | nil => exact .nil _
  | snoc h hs ih =>
    apply ControllerRun.snoc (ih ?_) (hs.cap_mono hf hm A N M hNM ht)
    intro hex
    exact g.terminal_no_step hf hm A N (ControllerState.exhausted_terminal hex) hs

theorem controller_completed_cap_mono (hNM : N ≤ M) (z : X)
    {d : g.ControllerMemory f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N (g.controllerInitial hf z) n (.completed d)) :
    g.ControllerRun hf hm A M (g.controllerInitial hf z) n (.completed d) :=
  h.cap_mono hf hm A N M hNM (by simp [ControllerState.isExhausted])

/-- All memory fields, including values, time, reservation and both address
logs, agree immediately before the lower controller's first budget refusal. -/
theorem controller_refusal_prefix (hNM : N ≤ M) (z : X)
    {v : g.PotentialAddress f m} {vs : List (g.PotentialAddress f m)}
    {d : g.ControllerMemory f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N (g.controllerInitial hf z) n (.exhausted v vs d)) :
    ∃ k, n = k + 1 ∧
      g.ControllerRun hf hm A N (g.controllerInitial hf z) k (.ready (v :: vs) d) ∧
      g.ControllerRun hf hm A M (g.controllerInitial hf z) k (.ready (v :: vs) d) ∧
      (N : ℝ) < d.reserved + A := by
  cases h with
  | snoc h hs =>
    cases hs with
    | refuse v vs d hb =>
      exact ⟨_, rfl, h, h.cap_mono hf hm A N M hNM (by simp [ControllerState.isExhausted]), hb⟩

end SqrtDiffusion.Algorithm.ShiftedGrid
