import SqrtDiffusion.Algorithm.ControllerBounds

/-! # The constructed, bounded-depth interaction tree

The continuations are indexed by unrestricted returned values, so the whole
tree need not be finite. Recursion uses the actual potential-frontier weight.
There is no fuel-zero abort and no assumed terminating local program.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

inductive CoarseReply (X : Type*) where
  | fail
  | sample (value : X)

inductive ControllerProtocol (g : ShiftedGrid) (f : ℝ) (m : ℕ) (X : Type*) where
  | completed (memory : g.ControllerMemory f m X)
  | exhausted (address : g.PotentialAddress f m) (tail : List (g.PotentialAddress f m))
      (memory : g.ControllerMemory f m X)
  | coarse (address : g.CoarseAddress f m) (memory : g.ControllerMemory f m X)
      (next : CoarseReply X → ControllerProtocol g f m X)
  | fine (address : g.PotentialAddress f m) (memory : g.ControllerMemory f m X)
      (next : X → ControllerProtocol g f m X)

/-- The tree is built from raw memory and the actual pending frontier. -/
def controllerTree (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (pending : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) :
    g.ControllerProtocol f m X :=
  match pending with
  | [] => .completed d
  | v :: vs =>
    if (N : ℝ) < d.reserved + A then .exhausted v vs d
    else if h : f < (g.intervalView v).length then
      let a := g.testedCoarse hf hm v h
      let charged := d.reserve v A
      .coarse a charged (fun r => match r with
        | .fail => controllerTree hf hm A N (g.coarseLeft a :: g.coarseRight a :: vs)
            (charged.reject a)
        | .sample z => controllerTree hf hm A N vs (charged.accept v z))
    else .fine v (d.reserve v A) (fun z =>
      controllerTree hf hm A N vs ((d.reserve v A).accept v z))
termination_by g.frontierWeight pending
decreasing_by
  · have hh := g.frontierWeight_reject_lt (g.testedCoarse hf hm v h) vs
    simpa only [g.testedCoarse_inclusion] using hh
  · exact g.frontierWeight_accept_lt v vs
  · exact g.frontierWeight_accept_lt v vs

namespace ControllerProtocol

/-- Every branch has at most n future local requests. This does not count work
performed by an external procedure before it supplies the next reply. -/
inductive Bounded : ℕ → g.ControllerProtocol f m X → Prop where
  | completed (n d) : Bounded n (.completed d)
  | exhausted (n v vs d) : Bounded n (.exhausted v vs d)
  | coarse {n a d next} (positive : 0 < n) (rest : ∀ r, Bounded (n - 1) (next r)) :
      Bounded n (.coarse a d next)
  | fine {n v d next} (positive : 0 < n) (rest : ∀ z, Bounded (n - 1) (next z)) :
      Bounded n (.fine v d next)

theorem Bounded.mono {n : ℕ} {p : g.ControllerProtocol f m X}
    (h : Bounded n p) {k : ℕ} (hn : n ≤ k) : Bounded k p := by
  induction h generalizing k with
  | completed => exact .completed _ _
  | exhausted => exact .exhausted _ _ _ _
  | coarse hp hr ih => exact .coarse (by omega) (fun r => ih r (by omega))
  | fine hp hr ih => exact .fine (by omega) (fun z => ih z (by omega))

end ControllerProtocol

theorem controllerTree_bounded (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)
    (pending : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X) :
    ControllerProtocol.Bounded (g.frontierWeight pending) (controllerTree hf hm A N pending d) := by
  generalize he : g.frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d with
  | h k ih =>
    cases pending with
    | nil => rw [controllerTree]; exact .completed _ _
    | cons v vs =>
      rw [controllerTree]
      split_ifs with hb hc
      · exact .exhausted _ _ _ _
      · have hp := g.potentialWeight_pos v
        have hk : 0 < k := by simp only [g.frontierWeight_cons] at he; omega
        apply ControllerProtocol.Bounded.coarse hk
        intro r
        cases r with
        | fail =>
          have hlt := g.frontierWeight_reject_lt (g.testedCoarse hf hm v hc) vs
          rw [g.testedCoarse_inclusion, he] at hlt
          exact (ih _ hlt _ _ rfl).mono (by omega)
        | sample z =>
          have hlt := g.frontierWeight_accept_lt v vs
          rw [he] at hlt
          exact (ih _ hlt _ _ rfl).mono (by omega)
      · have hp := g.potentialWeight_pos v
        have hk : 0 < k := by simp only [g.frontierWeight_cons] at he; omega
        apply ControllerProtocol.Bounded.fine hk
        intro z
        have hlt := g.frontierWeight_accept_lt v vs
        rw [he] at hlt
        exact (ih _ hlt _ _ rfl).mono (by omega)

theorem controllerTree_initial_bounded (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ) (z : X) :
    ControllerProtocol.Bounded (Fintype.card (g.PotentialAddress f m))
      (controllerTree hf hm A N ((g.forestSeeds hf m).map g.seedAddress)
        ⟨g.origin, z, 0, [], [], []⟩) := by
  simpa only [g.frontierWeight_initial_eq_card hf hm] using
    controllerTree_bounded hf hm A N ((g.forestSeeds hf m).map g.seedAddress)
      (⟨g.origin, z, 0, [], [], []⟩ : g.ControllerMemory f m X)

end SqrtDiffusion.Algorithm.ShiftedGrid
