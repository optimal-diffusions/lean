import SqrtDiffusion.Algorithm.ExactStoppingForest

/-! # The direct adaptive request/response controller

These are raw states and explicit administrative transitions. Local replies are
values, not programs or certificates. No local running-time, oracle-cost, law,
or accuracy assertion is encoded in the state. Terminal states have no outgoing
transition. Reservations are real and are made before dispatch, without refund.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm
namespace ShiftedGrid

variable (g : ShiftedGrid) (f : ℝ) (m : ℕ) (X : Type*)

/-- Pure bookkeeping; none of these fields assert an invariant. -/
structure ControllerMemory where
  time : ℝ
  value : X
  reserved : ℝ
  requested : List (g.PotentialAddress f m)
  accepted : List (g.PotentialAddress f m)
  rejected : List (g.CoarseAddress f m)

namespace ControllerMemory
variable {g f m X}

def reserve (d : g.ControllerMemory f m X) (v : g.PotentialAddress f m) (A : ℝ) :
    g.ControllerMemory f m X :=
  { d with reserved := d.reserved + A, requested := d.requested ++ [v] }

def accept (d : g.ControllerMemory f m X) (v : g.PotentialAddress f m) (z : X) :
    g.ControllerMemory f m X :=
  { d with time := (g.intervalView v).right, value := z, accepted := d.accepted ++ [v] }

def reject (d : g.ControllerMemory f m X) (a : g.CoarseAddress f m) :
    g.ControllerMemory f m X := { d with rejected := d.rejected ++ [a] }

end ControllerMemory

inductive ControllerState where
  | ready (pending : List (g.PotentialAddress f m)) (memory : g.ControllerMemory f m X)
  | coarse (address : g.CoarseAddress f m) (tail : List (g.PotentialAddress f m))
      (memory : g.ControllerMemory f m X)
  | fine (address : g.PotentialAddress f m) (tail : List (g.PotentialAddress f m))
      (memory : g.ControllerMemory f m X)
  | completed (memory : g.ControllerMemory f m X)
  | exhausted (address : g.PotentialAddress f m) (tail : List (g.PotentialAddress f m))
      (memory : g.ControllerMemory f m X)

namespace ControllerState
variable {g f m X}

def memory : g.ControllerState f m X → g.ControllerMemory f m X
  | .ready _ d | .coarse _ _ d | .fine _ _ d | .completed d | .exhausted _ _ d => d

def pending : g.ControllerState f m X → List (g.PotentialAddress f m)
  | .ready vs _ => vs
  | .coarse a vs _ => g.coarseInclusion a :: vs
  | .fine v vs _ | .exhausted v vs _ => v :: vs
  | .completed _ => []

def isTerminal : g.ControllerState f m X → Prop
  | .completed _ | .exhausted _ _ _ => True
  | _ => False

def isAwaiting : g.ControllerState f m X → Prop
  | .coarse _ _ _ | .fine _ _ _ => True
  | _ => False

end ControllerState

variable {f m X}

/-- The original initial partition order, with no supplied traversal. -/
def controllerInitial (hf : 0 < f) (z : X) : g.ControllerState f m X :=
  .ready ((g.forestSeeds hf m).map g.seedAddress) ⟨g.origin, z, 0, [], [], []⟩

/-- Recover the coarse tag from the literal length test. -/
def testedCoarse (hf : 0 < f) (hm : 1 ≤ m) (v : g.PotentialAddress f m)
    (h : f < (g.intervalView v).length) : g.CoarseAddress f m :=
  (g.coarseAddressEquiv hf hm).symm ⟨v, h⟩

@[simp] theorem testedCoarse_inclusion (hf : 0 < f) (hm : 1 ≤ m)
    (v : g.PotentialAddress f m) (h : f < (g.intervalView v).length) :
    g.coarseInclusion (g.testedCoarse hf hm v h) = v :=
  congrArg Subtype.val ((g.coarseAddressEquiv hf hm).apply_symm_apply ⟨v, h⟩)

/-- Actual completion-before-budget-before-length-test observation. -/
def controllerDispatch (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (pending : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) :
    g.ControllerState f m X :=
  match pending with
  | [] => .completed d
  | v :: vs =>
    if (N : ℝ) < d.reserved + A then .exhausted v vs d
    else if h : f < (g.intervalView v).length then
      .coarse (g.testedCoarse hf hm v h) vs (d.reserve v A)
    else .fine v vs (d.reserve v A)

/-- Only the listed source transitions exist. In particular, fine calls cannot
reject and neither kind of terminal state admits an operational self-loop. -/
inductive ControllerStep (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ) :
    g.ControllerState f m X → g.ControllerState f m X → Prop where
  | finish (d) : ControllerStep hf hm A N (.ready [] d) (.completed d)
  | refuse (v vs d) (h : (N : ℝ) < d.reserved + A) :
      ControllerStep hf hm A N (.ready (v :: vs) d) (.exhausted v vs d)
  | dispatchCoarse (v vs d) (budget : d.reserved + A ≤ N)
      (coarse : f < (g.intervalView v).length) :
      ControllerStep hf hm A N (.ready (v :: vs) d)
        (.coarse (g.testedCoarse hf hm v coarse) vs (d.reserve v A))
  | dispatchFine (v vs d) (budget : d.reserved + A ≤ N)
      (fine : (g.intervalView v).length ≤ f) :
      ControllerStep hf hm A N (.ready (v :: vs) d) (.fine v vs (d.reserve v A))
  | fail (a vs d) : ControllerStep hf hm A N (.coarse a vs d)
      (.ready (g.coarseLeft a :: g.coarseRight a :: vs) (d.reject a))
  | coarseSample (a vs d) (z : X) : ControllerStep hf hm A N (.coarse a vs d)
      (.ready vs (d.accept (g.coarseInclusion a) z))
  | fineSample (v vs d) (z : X) : ControllerStep hf hm A N (.fine v vs d)
      (.ready vs (d.accept v z))

theorem controllerDispatch_step (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (pending : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) :
    g.ControllerStep hf hm A N (.ready pending d) (g.controllerDispatch hf hm A N pending d) := by
  cases pending with
  | nil => exact .finish d
  | cons v vs =>
    by_cases hb : (N : ℝ) < d.reserved + A
    · simpa only [controllerDispatch, ite_eq_left hb] using
        (ControllerStep.refuse (g := g) (hf := hf) (hm := hm) (A := A) (N := N) v vs d hb)
    · by_cases hc : f < (g.intervalView v).length
      · simpa only [controllerDispatch, ite_eq_right hb, dite_eq_left hc] using
          (ControllerStep.dispatchCoarse (g := g) (hf := hf) (hm := hm) (A := A) (N := N) v vs d (le_of_not_gt hb) hc)
      · simpa only [controllerDispatch, ite_eq_right hb, dite_eq_right hc] using
          (ControllerStep.dispatchFine (g := g) (hf := hf) (hm := hm) (A := A) (N := N) v vs d (le_of_not_gt hb)
            (le_of_not_gt hc))

/-- Every finite unpadded execution, recording its actual transition count. -/
inductive ControllerRun (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ) :
    g.ControllerState f m X → ℕ → g.ControllerState f m X → Prop where
  | nil (s) : ControllerRun hf hm A N s 0 s
  | snoc {s t u n} (run : ControllerRun hf hm A N s n t)
      (step : g.ControllerStep hf hm A N t u) : ControllerRun hf hm A N s (n + 1) u

abbrev ControllerReachable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ) (z : X)
    (s : g.ControllerState f m X) := ∃ n, g.ControllerRun hf hm A N (g.controllerInitial hf z) n s

theorem terminal_no_step (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    {s t : g.ControllerState f m X} (hs : s.isTerminal) : ¬g.ControllerStep hf hm A N s t := by
  intro h
  cases h <;> exact hs

/-- The coarse/fine request contains the actual interval and current value. -/
def controllerRequest : g.ControllerState f m X → Option (InitialCell × X)
  | .coarse a _ d => some (g.intervalView (g.coarseInclusion a), d.value)
  | .fine v _ d => some (g.intervalView v, d.value)
  | _ => none

/-- An unscaled completed value has a different tag from budget exhaustion. -/
inductive ControllerResult (X : Type*) where
  | completed (value : X)
  | budgetExhausted

def controllerResult : g.ControllerState f m X → Option (ControllerResult X)
  | .completed d => some (.completed d.value)
  | .exhausted _ _ _ => some .budgetExhausted
  | _ => none

end ShiftedGrid
end SqrtDiffusion.Algorithm
