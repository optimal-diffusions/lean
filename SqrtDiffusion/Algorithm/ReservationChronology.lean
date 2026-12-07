import SqrtDiffusion.Algorithm.ControllerBounds

/-! # Exact real-valued reservation chronology

Every dispatch charges A, including calls followed by Fail. No assertion about
actual score-query traces is made here. A is not rounded to a natural number.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}
variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

/-- A proposition derived for reached raw states, never a controller input. -/
def ReservationInvariant (s : g.ControllerState f m X) : Prop :=
  s.memory.reserved = (s.memory.requested.length : ℝ) * A ∧
  0 ≤ s.memory.reserved ∧ s.memory.reserved ≤ N

theorem ControllerStep.reservationInvariant {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hs : ReservationInvariant A N s) (hA : 0 ≤ A) :
    ReservationInvariant A N t := by
  cases h with
  | finish => exact hs
  | refuse => exact hs
  | dispatchCoarse v vs d hb hc =>
    rcases hs with ⟨he, h0, _⟩
    change d.reserved = (d.requested.length : ℝ) * A at he
    change 0 ≤ d.reserved at h0
    change (d.reserved + A = ((d.requested ++ [v]).length : ℝ) * A) ∧
      0 ≤ d.reserved + A ∧ d.reserved + A ≤ N
    refine ⟨?_, add_nonneg h0 hA, hb⟩
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rw [he]
    ring
  | dispatchFine v vs d hb hc =>
    rcases hs with ⟨he, h0, _⟩
    change d.reserved = (d.requested.length : ℝ) * A at he
    change 0 ≤ d.reserved at h0
    change (d.reserved + A = ((d.requested ++ [v]).length : ℝ) * A) ∧
      0 ≤ d.reserved + A ∧ d.reserved + A ≤ N
    refine ⟨?_, add_nonneg h0 hA, hb⟩
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rw [he]
    ring
  | fail => exact hs
  | coarseSample => exact hs
  | fineSample => exact hs

theorem controller_reservations (hA : 0 ≤ A) (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : ReservationInvariant A N s := by
  obtain ⟨n, h⟩ := h
  induction h with
  | nil => simp [ReservationInvariant, controllerInitial, ControllerState.memory]
  | snoc h hs ih => exact hs.reservationInvariant hf hm A N ih hA

theorem controller_request_floor_bound (hA : 0 < A) (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    s.memory.requested.length ≤ ⌊(N : ℝ) / A⌋₊ := by
  obtain ⟨he, _, hb⟩ := controller_reservations hf hm A N hA.le z h
  apply Nat.le_floor
  apply (le_div_iff₀ hA).2
  rwa [← he]

/-- Only a refusal creates an exhausted state; completion is a separate tag. -/
theorem controller_exhausted_strict (z : X) {v : g.PotentialAddress f m}
    {vs : List (g.PotentialAddress f m)} {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.exhausted v vs d)) : (N : ℝ) < d.reserved + A := by
  obtain ⟨n, h⟩ := h
  cases h with
  | snoc _ hs => cases hs; assumption

theorem controller_exhausted_bounds (hA : 0 ≤ A) (z : X) {v : g.PotentialAddress f m}
    {vs : List (g.PotentialAddress f m)} {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.exhausted v vs d)) :
    d.reserved ≤ N ∧ (N : ℝ) < d.reserved + A :=
  ⟨(controller_reservations hf hm A N hA z h).2.2,
    controller_exhausted_strict hf hm A N z h⟩

/-- A sufficient cap for the finite controller, not an assertion about source W. -/
theorem controller_no_exhaustion (hA : 0 ≤ A)
    (hcap : A * Fintype.card (g.PotentialAddress f m) ≤ N) (z : X)
    {v : g.PotentialAddress f m} {vs : List (g.PotentialAddress f m)}
    {d : g.ControllerMemory f m X} :
    ¬g.ControllerReachable hf hm A N z (.exhausted v vs d) := by
  rintro ⟨n, h⟩
  cases h with
  | @snoc t u n h hs =>
    cases hs with
    | refuse v vs d hb =>
      have hr : g.ControllerReachable hf hm A N z (.ready (v :: vs) d) := ⟨_, h⟩
      have he := (controller_reservations hf hm A N hA z hr).1
      have hc := controller_request_credit_bound hf hm A N z hr
      have hp := g.potentialWeight_pos v
      simp only [ControllerState.memory, ControllerState.requestCredit, g.frontierWeight_cons] at he hc
      have hn : d.requested.length + 1 ≤ Fintype.card (g.PotentialAddress f m) := by omega
      have hn' : (d.requested.length : ℝ) + 1 ≤ Fintype.card (g.PotentialAddress f m) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_left hn' hA
      nlinarith

/-- The exactly equal reservation is permitted, without changing the cap. -/
theorem controllerDispatch_equal_cap (pending : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) (he : d.reserved + A = N) :
    ∀ v vs, pending = v :: vs →
      (g.controllerDispatch hf hm A N pending d).memory.reserved = N := by
  intro v vs hp
  subst pending
  have hb : ¬(N : ℝ) < d.reserved + A := by rw [he]; exact lt_irrefl _
  simp only [controllerDispatch, ite_eq_right hb]
  split <;> simpa only [ControllerState.memory, ControllerMemory.reserve] using he

/-- Reservations are never refunded, including on coarse Fail. -/
theorem ControllerStep.reserved_mono (hA : 0 ≤ A) {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) : s.memory.reserved ≤ t.memory.reserved := by
  cases h <;> simp only [ControllerState.memory, ControllerMemory.reserve,
    ControllerMemory.reject, ControllerMemory.accept] <;> linarith

end SqrtDiffusion.Algorithm.ShiftedGrid
