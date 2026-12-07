import SqrtDiffusion.Algorithm.ControllerCaps
import SqrtDiffusion.Algorithm.ControllerProtocolTrace

/-! # Deterministic replay with matching observations and reply values

A finite input tape records administrative observations and supplied raw replies.
It contains no local program or eventual-return premise. Replaying the same tape
at a larger cap preserves every non-refused lower-cap transition and endpoint.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

inductive ControllerInput (X : Type*) where
  | observe
  | fail
  | sample (value : X)

/-- Invalid phase/input pairs and terminal states admit no transition. -/
def controllerNext (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (s : g.ControllerState f m X) (input : ControllerInput X) : Option (g.ControllerState f m X) :=
  match s, input with
  | .ready vs d, .observe => some (g.controllerDispatch hf hm A N vs d)
  | .coarse a vs d, .fail => some (.ready (g.coarseLeft a :: g.coarseRight a :: vs) (d.reject a))
  | .coarse a vs d, .sample z => some (.ready vs (d.accept (g.coarseInclusion a) z))
  | .fine v vs d, .sample z => some (.ready vs (d.accept v z))
  | _, _ => none

/-- Literal deterministic replay of the entire finite administrative input tape. -/
def controllerReplay (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (s : g.ControllerState f m X) : List (ControllerInput X) → Option (g.ControllerState f m X)
  | [] => some s
  | input :: rest => (controllerNext hf hm A N s input).bind
      (fun next => controllerReplay hf hm A N next rest)

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

theorem controllerNext_step {s t : g.ControllerState f m X} {input : ControllerInput X}
    (h : controllerNext hf hm A N s input = some t) : g.ControllerStep hf hm A N s t := by
  cases s <;> cases input <;>
    simp only [controllerNext, Option.some.injEq, reduceCtorEq] at h
  all_goals subst t
  · exact g.controllerDispatch_step hf hm A N _ _
  · exact .fail _ _ _
  · exact .coarseSample _ _ _ _
  · exact .fineSample _ _ _ _

theorem ControllerStep.exists_input {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) :
    ∃ input, controllerNext hf hm A N s input = some t := by
  cases h with
  | finish d => exact ⟨.observe, rfl⟩
  | refuse v vs d hb =>
    exact ⟨.observe, by simp only [controllerNext, controllerDispatch, ite_eq_left hb]⟩
  | dispatchCoarse v vs d hb hc =>
    exact ⟨.observe, by simp only [controllerNext, controllerDispatch,
      ite_eq_right (not_lt_of_ge hb), dite_eq_left hc]⟩
  | dispatchFine v vs d hb hc =>
    exact ⟨.observe, by simp only [controllerNext, controllerDispatch,
      ite_eq_right (not_lt_of_ge hb), dite_eq_right (not_lt_of_ge hc)]⟩
  | fail a vs d => exact ⟨.fail, rfl⟩
  | coarseSample a vs d z => exact ⟨.sample z, rfl⟩
  | fineSample v vs d z => exact ⟨.sample z, rfl⟩

theorem controllerStep_iff_next {s t : g.ControllerState f m X} :
    g.ControllerStep hf hm A N s t ↔ ∃ input, controllerNext hf hm A N s input = some t :=
  ⟨ControllerStep.exists_input hf hm A N, fun ⟨_, h⟩ => controllerNext_step hf hm A N h⟩

theorem controllerReplay_run {s t : g.ControllerState f m X} {inputs : List (ControllerInput X)}
    (h : controllerReplay hf hm A N s inputs = some t) :
    g.ControllerRun hf hm A N s inputs.length t := by
  induction inputs generalizing s with
  | nil => simp only [controllerReplay, Option.some.injEq] at h; subst t; exact .nil _
  | cons input rest ih =>
    simp only [controllerReplay, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ht⟩ := h
    exact (ih ht).prepend hf hm A N (controllerNext_step hf hm A N hu)

theorem controllerReplay_append (s : g.ControllerState f m X)
    (left right : List (ControllerInput X)) :
    controllerReplay hf hm A N s (left ++ right) =
      (controllerReplay hf hm A N s left).bind (fun t => controllerReplay hf hm A N t right) := by
  induction left generalizing s with
  | nil => rfl
  | cons input rest ih => simp only [List.cons_append, controllerReplay, ih, Option.bind_assoc]

/-- Every actual finite operational trace has a literal matching input tape. -/
theorem ControllerRun.exists_inputs {s t : g.ControllerState f m X} {n : ℕ}
    (run : g.ControllerRun hf hm A N s n t) :
    ∃ inputs : List (ControllerInput X), inputs.length = n ∧
      controllerReplay hf hm A N s inputs = some t := by
  induction run with
  | nil => exact ⟨[], rfl, rfl⟩
  | snoc run step ih =>
    obtain ⟨inputs, hlen, hrun⟩ := ih
    obtain ⟨input, hnext⟩ := step.exists_input hf hm A N
    refine ⟨inputs ++ [input], by simp only [List.length_append, List.length_singleton, hlen], ?_⟩
    rw [controllerReplay_append, hrun]
    simp only [Option.bind_some, controllerReplay, hnext]

/-- Ready observations have exactly the result computed by the explicit dispatch. -/
theorem ControllerStep.ready_eq_dispatch (pending : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) {t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N (.ready pending d) t) :
    t = g.controllerDispatch hf hm A N pending d := by
  obtain ⟨input, hi⟩ := h.exists_input hf hm A N
  cases input <;> simp only [controllerNext, Option.some.injEq, reduceCtorEq] at hi
  exact hi.symm

theorem ControllerStep.ready_deterministic (pending : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) {t u : g.ControllerState f m X}
    (ht : g.ControllerStep hf hm A N (.ready pending d) t)
    (hu : g.ControllerStep hf hm A N (.ready pending d) u) : t = u :=
  (ht.ready_eq_dispatch hf hm A N pending d).trans
    (hu.ready_eq_dispatch hf hm A N pending d).symm

/-- Exactly one rank unit is spent by a feasible Ready dispatch. -/
theorem controllerDispatch_rank_drop_one (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (hb : d.reserved + A ≤ N) :
    (g.controllerDispatch hf hm A N (v :: vs) d).rank + 1 =
      (ControllerState.ready (v :: vs) d).rank := by
  simp only [controllerDispatch, ite_eq_right (not_lt_of_ge hb)]
  split <;> simp [ControllerState.rank, g.testedCoarse_inclusion]

/-- On a nonempty frontier, rank drop by exactly one characterizes a funded
local dispatch; a refusal instead jumps directly to terminal rank zero. -/
theorem controllerDispatch_rank_drop_one_iff (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) :
    ((g.controllerDispatch hf hm A N (v :: vs) d).rank + 1 =
      (ControllerState.ready (v :: vs) d).rank) ↔ d.reserved + A ≤ N := by
  constructor
  · intro he
    by_contra hb
    have hp := g.potentialWeight_pos v
    simp only [controllerDispatch, ite_eq_left (lt_of_not_ge hb), ControllerState.rank,
      g.frontierWeight_cons] at he
    omega
  · exact controllerDispatch_rank_drop_one hf hm A N v vs d

variable (M : ℕ)

/-- Before a lower cap refuses, observation is literally cap-independent. -/
theorem controllerDispatch_cap_mono (hNM : N ≤ M)
    (pending : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (h : ¬(g.controllerDispatch hf hm A N pending d).isExhausted) :
    g.controllerDispatch hf hm A M pending d = g.controllerDispatch hf hm A N pending d := by
  cases pending with
  | nil => rfl
  | cons v vs =>
    have hb : d.reserved + A ≤ N := by
      by_contra hh
      exact h (by simp only [controllerDispatch, ite_eq_left (lt_of_not_ge hh),
        ControllerState.isExhausted])
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    simp only [controllerDispatch, ite_eq_right (not_lt_of_ge hb),
      ite_eq_right (not_lt_of_ge (hb.trans hNM'))]

theorem controllerNext_cap_mono (hNM : N ≤ M) {s t : g.ControllerState f m X}
    {input : ControllerInput X} (h : controllerNext hf hm A N s input = some t)
    (ht : ¬t.isExhausted) : controllerNext hf hm A M s input = some t := by
  cases s with
  | ready vs d =>
    cases input with
    | observe =>
      simp only [controllerNext, Option.some.injEq] at h ⊢
      rw [controllerDispatch_cap_mono hf hm A N M hNM vs d (by simpa only [h] using ht)]
      exact h
    | fail => simp [controllerNext] at h
    | sample z => simp [controllerNext] at h
  | coarse a vs d => cases input <;> simpa only [controllerNext] using h
  | fine v vs d => cases input <;> simpa only [controllerNext] using h
  | completed d => cases input <;> simpa only [controllerNext] using h
  | exhausted v vs d => cases input <;> simpa only [controllerNext] using h

private theorem replay_start_not_exhausted {s t : g.ControllerState f m X}
    {inputs : List (ControllerInput X)} (h : controllerReplay hf hm A N s inputs = some t)
    (ht : ¬t.isExhausted) : ¬s.isExhausted := by
  intro hs
  cases s <;> try contradiction
  rename_i v vs d
  cases inputs with
  | nil => simp only [controllerReplay, Option.some.injEq] at h; subst t; exact ht hs
  | cons input rest => cases input <;> simp [controllerReplay, controllerNext] at h

/-- The identical complete input tape reproduces every unrefused lower-cap replay. -/
theorem controllerReplay_cap_mono (hNM : N ≤ M) {s t : g.ControllerState f m X}
    {inputs : List (ControllerInput X)} (h : controllerReplay hf hm A N s inputs = some t)
    (ht : ¬t.isExhausted) : controllerReplay hf hm A M s inputs = some t := by
  induction inputs generalizing s with
  | nil => exact h
  | cons input rest ih =>
    simp only [controllerReplay, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, hu, hrest⟩ := h
    have hne := replay_start_not_exhausted hf hm A N hrest ht
    exact ⟨u, controllerNext_cap_mono hf hm A N M hNM hu hne, ih hrest⟩

/-- Independently provided replays with matching administrative observations and
returned values have equal endpoints until the lower replay refuses. -/
theorem controllerReplay_matched_caps_eq (hNM : N ≤ M) {s t u : g.ControllerState f m X}
    {inputs : List (ControllerInput X)} (hlow : controllerReplay hf hm A N s inputs = some t)
    (hhigh : controllerReplay hf hm A M s inputs = some u) (ht : ¬t.isExhausted) : t = u :=
  Option.some.inj ((controllerReplay_cap_mono hf hm A N M hNM hlow ht).symm.trans hhigh)

end SqrtDiffusion.Algorithm.ShiftedGrid
