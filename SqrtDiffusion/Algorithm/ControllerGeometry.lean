import SqrtDiffusion.Algorithm.ControllerBounds

/-! # Derived geometric chronology and exact traversal counts

The accepted prefix and pending frontier are proved to be positive interval
chains. These facts are consequences of initialization and explicit steps.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}
variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

def ControllerChainInvariant (s : g.ControllerState f m X) : Prop :=
  IntervalChain g.origin (s.memory.accepted.map g.intervalView) s.memory.time ∧
    IntervalChain s.memory.time (s.pending.map g.intervalView) g.terminal

private theorem chain_cons_iff {a b : ℝ} {v : InitialCell} {vs : List InitialCell} :
    IntervalChain a (v :: vs) b ↔
      a = v.left ∧ v.left < v.right ∧ IntervalChain v.right vs b := by
  constructor
  · intro h
    cases h with
    | cons _ hp ht => exact ⟨rfl, hp, ht⟩
  · rintro ⟨rfl, hp, ht⟩
    exact .cons _ hp ht

private theorem chain_nil_iff {a b : ℝ} : IntervalChain a [] b ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

private theorem accept_chains {v : g.PotentialAddress f m} {vs : List (g.PotentialAddress f m)}
    {d : g.ControllerMemory f m X} (z : X)
    (h : IntervalChain g.origin (d.accepted.map g.intervalView) d.time ∧
      IntervalChain d.time ((v :: vs).map g.intervalView) g.terminal) :
    IntervalChain g.origin ((d.accept v z).accepted.map g.intervalView) (d.accept v z).time ∧
      IntervalChain (d.accept v z).time (vs.map g.intervalView) g.terminal := by
  rcases h with ⟨ha, hp⟩
  obtain ⟨he, hpos, hrest⟩ := chain_cons_iff.mp hp
  refine ⟨?_, hrest⟩
  simp only [ControllerMemory.accept, List.map_append, List.map_singleton]
  rw [he] at ha
  exact ha.append (IntervalChain.cons _ hpos (IntervalChain.nil _))

theorem ControllerStep.chainInvariant {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hs : ControllerChainInvariant s) :
    ControllerChainInvariant t := by
  cases h with
  | finish => exact hs
  | refuse => exact hs
  | dispatchCoarse v vs d hb hc =>
    simpa only [ControllerChainInvariant, ControllerState.memory, ControllerState.pending,
      ControllerMemory.reserve, g.testedCoarse_inclusion] using hs
  | dispatchFine => exact hs
  | fail a vs d =>
    rcases hs with ⟨ha, hp⟩
    refine ⟨ha, ?_⟩
    change IntervalChain d.time
      ((g.coarseInclusion a :: vs).map g.intervalView) g.terminal at hp
    obtain ⟨he, _, hrest⟩ := chain_cons_iff.mp hp
    change IntervalChain d.time _ g.terminal
    rw [he]
    exact (g.coarseChildren_chain a).append hrest
  | coarseSample a vs d z => exact accept_chains z hs
  | fineSample v vs d z => exact accept_chains z hs

theorem controller_chains (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : ControllerChainInvariant s := by
  obtain ⟨n, h⟩ := h
  induction h with
  | nil =>
    constructor
    · exact IntervalChain.nil _
    · change IntervalChain g.origin
        (((g.forestSeeds hf m).map g.seedAddress).map g.intervalView) g.terminal
      simp only [List.map_map, Function.comp_def, g.seedAddress_view]
      rw [g.forestSeeds_view]
      exact g.rootPartition_chain hf hm
  | snoc h hs ih => exact hs.chainInvariant hf hm A N ih

theorem controller_pending_head_start (z : X) {s : g.ControllerState f m X}
    {v : g.PotentialAddress f m} {vs : List (g.PotentialAddress f m)}
    (h : g.ControllerReachable hf hm A N z s) (hp : s.pending = v :: vs) :
    (g.intervalView v).left = s.memory.time ∧ s.memory.time < (g.intervalView v).right := by
  have hc := (controller_chains hf hm A N z h).2
  rw [hp] at hc
  obtain ⟨he, hpos, _⟩ := chain_cons_iff.mp hc
  exact ⟨he.symm, by rw [he]; exact hpos⟩

theorem controller_completed_time (z : X) {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.completed d)) : d.time = g.terminal := by
  have hc := (controller_chains hf hm A N z h).2
  exact chain_nil_iff.mp hc

theorem controller_fine_request (z : X) {v : g.PotentialAddress f m}
    {vs : List (g.PotentialAddress f m)} {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.fine v vs d)) : (g.intervalView v).length ≤ f := by
  obtain ⟨n, h⟩ := h
  cases h with
  | snoc _ hs => cases hs; assumption

namespace ControllerState

def awaitingCount : g.ControllerState f m X → ℕ
  | .coarse _ _ _ | .fine _ _ _ => 1
  | _ => 0

end ControllerState

def ControllerCountInvariant (initialCount : ℕ) (s : g.ControllerState f m X) : Prop :=
  s.memory.requested.length = s.memory.accepted.length + s.memory.rejected.length + s.awaitingCount ∧
    s.pending.length + s.memory.accepted.length = initialCount + s.memory.rejected.length

theorem ControllerStep.countInvariant {initialCount : ℕ} {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hs : ControllerCountInvariant initialCount s) :
    ControllerCountInvariant initialCount t := by
  cases h <;>
    dsimp [ControllerCountInvariant, ControllerState.memory, ControllerState.pending,
      ControllerState.awaitingCount, ControllerMemory.reserve, ControllerMemory.accept,
      ControllerMemory.reject] at hs ⊢ <;>
    (try simp only [List.length_append, List.length_cons, List.length_nil] at hs ⊢) <;> omega

theorem controller_counts (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    ControllerCountInvariant (g.rootPartition f m).length s := by
  obtain ⟨n, h⟩ := h
  induction h with
  | nil => simp [ControllerCountInvariant, controllerInitial, ControllerState.memory,
      ControllerState.pending, ControllerState.awaitingCount, g.forestSeeds_length]
  | snoc h hs ih => exact hs.countInvariant hf hm A N ih

theorem controller_completed_counts (z : X) {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.completed d)) :
    d.requested.length = (g.rootPartition f m).length + 2 * d.rejected.length ∧
      d.accepted.length = (g.rootPartition f m).length + d.rejected.length := by
  have hc := controller_counts hf hm A N z h
  simp only [ControllerCountInvariant, ControllerState.memory, ControllerState.pending,
    ControllerState.awaitingCount, List.length_nil] at hc
  omega

/-- Successful replies strictly advance the actual current time. -/
theorem controller_coarse_sample_advance (z : X) (a : g.CoarseAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) (returned : X)
    (h : g.ControllerReachable hf hm A N z (.coarse a vs d)) :
    d.time < (d.accept (g.coarseInclusion a) returned).time :=
  (controller_pending_head_start hf hm A N z h rfl).2

theorem controller_fine_sample_advance (z : X) (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) (returned : X)
    (h : g.ControllerReachable hf hm A N z (.fine v vs d)) :
    d.time < (d.accept v returned).time :=
  (controller_pending_head_start hf hm A N z h rfl).2

/-- Failure records the decision, preserving both time and the current value. -/
theorem controller_fail_preserves (a : g.CoarseAddress f m) (d : g.ControllerMemory f m X) :
    (d.reject a).time = d.time ∧ (d.reject a).value = d.value ∧
      (d.reject a).reserved = d.reserved := ⟨rfl, rfl, rfl⟩

theorem ControllerStep.time_mono (z : X) {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hr : g.ControllerReachable hf hm A N z s) :
    s.memory.time ≤ t.memory.time := by
  cases h with
  | coarseSample a vs d returned =>
    exact (controller_coarse_sample_advance hf hm A N z a vs d returned hr).le
  | fineSample v vs d returned =>
    exact (controller_fine_sample_advance hf hm A N z v vs d returned hr).le
  | _ => exact le_rfl

end SqrtDiffusion.Algorithm.ShiftedGrid
