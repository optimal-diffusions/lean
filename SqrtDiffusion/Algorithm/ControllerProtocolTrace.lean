import SqrtDiffusion.Algorithm.ControllerProtocol

/-! # Finite branches of the constructed request/response protocol

A branch supplies finitely many actual reply values and ends at a protocol leaf.
The correspondence below constructs the exact administrative run for those
choices. It does not assume or assert that an external local routine returns.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

namespace ControllerProtocol

/-- A chosen finite branch, counting the local requests whose replies it supplies. -/
inductive Branch : g.ControllerProtocol f m X → ℕ → g.ControllerState f m X → Prop where
  | completed (d) : Branch (.completed d) 0 (.completed d)
  | exhausted (v vs d) : Branch (.exhausted v vs d) 0 (.exhausted v vs d)
  | coarse {a d next r terminal} (reply : CoarseReply X)
      (rest : Branch (next reply) r terminal) : Branch (.coarse a d next) (r + 1) terminal
  | fine {v d next r terminal} (value : X)
      (rest : Branch (next value) r terminal) : Branch (.fine v d next) (r + 1) terminal

theorem Branch.terminal {p : g.ControllerProtocol f m X} {r : ℕ}
    {s : g.ControllerState f m X} (h : Branch p r s) : s.isTerminal := by
  induction h with
  | completed => trivial
  | exhausted => trivial
  | coarse reply rest ih => exact ih
  | fine value rest ih => exact ih

theorem Bounded.branch_length_le {n : ℕ} {p : g.ControllerProtocol f m X}
    (h : Bounded n p) {r : ℕ} {s : g.ControllerState f m X} (branch : Branch p r s) : r ≤ n := by
  induction branch generalizing n with
  | completed => omega
  | exhausted => omega
  | coarse reply rest ih =>
    cases h with
    | coarse hn hr => have := ih (hr reply); omega
  | fine value rest ih =>
    cases h with
    | fine hn hr => have := ih (hr value); omega

end ControllerProtocol

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

/-- Prefixing one actual transition increases the recorded administrative count by one. -/
theorem ControllerRun.prepend {s t u : g.ControllerState f m X} {n : ℕ}
    (run : g.ControllerRun hf hm A N t n u) (step : g.ControllerStep hf hm A N s t) :
    g.ControllerRun hf hm A N s (n + 1) u := by
  induction run with
  | nil => exact .snoc (.nil _) step
  | snoc run last ih => exact .snoc ih last

/-- Every finite branch of the constructed tree is an actual source-ordered run.
Each supplied reply contributes dispatch and reply transitions; the terminal
completion or budget refusal contributes the final one. -/
theorem controllerTree_branch_run (pending : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) {r : ℕ} {terminal : g.ControllerState f m X}
    (branch : ControllerProtocol.Branch (controllerTree hf hm A N pending d) r terminal) :
    g.ControllerRun hf hm A N (.ready pending d) (2 * r + 1) terminal := by
  generalize he : g.frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d r terminal with
  | h k ih =>
    cases pending with
    | nil =>
      rw [controllerTree] at branch
      cases branch
      exact .snoc (.nil _) (.finish d)
    | cons v vs =>
      rw [controllerTree] at branch
      split_ifs at branch with hb hc
      · cases branch
        exact .snoc (.nil _) (.refuse v vs d hb)
      · cases branch with
        | coarse reply rest =>
          cases reply with
          | fail =>
            have hlt := g.frontierWeight_reject_lt (g.testedCoarse hf hm v hc) vs
            rw [g.testedCoarse_inclusion, he] at hlt
            have hrun := ih _ hlt _ _ rest rfl
            have hreply := ControllerStep.fail (g := g) (hf := hf) (hm := hm) (A := A) (N := N)
              (g.testedCoarse hf hm v hc) vs (d.reserve v A)
            have hdispatch := ControllerStep.dispatchCoarse (g := g) (hf := hf) (hm := hm)
              (A := A) (N := N) v vs d (le_of_not_gt hb) hc
            have hfull := (hrun.prepend hf hm A N hreply).prepend hf hm A N hdispatch
            convert hfull using 1
          | sample z =>
            have hlt := g.frontierWeight_accept_lt v vs
            rw [he] at hlt
            have hrun := ih _ hlt _ _ rest rfl
            have hreply : g.ControllerStep hf hm A N
                (.coarse (g.testedCoarse hf hm v hc) vs (d.reserve v A))
                (.ready vs ((d.reserve v A).accept v z)) := by
              simpa only [g.testedCoarse_inclusion] using
                (ControllerStep.coarseSample (g := g) (hf := hf) (hm := hm) (A := A) (N := N)
                  (g.testedCoarse hf hm v hc) vs (d.reserve v A) z)
            have hdispatch := ControllerStep.dispatchCoarse (g := g) (hf := hf) (hm := hm)
              (A := A) (N := N) v vs d (le_of_not_gt hb) hc
            have hfull := (hrun.prepend hf hm A N hreply).prepend hf hm A N hdispatch
            convert hfull using 1
      · cases branch with
        | fine z rest =>
          have hlt := g.frontierWeight_accept_lt v vs
          rw [he] at hlt
          have hrun := ih _ hlt _ _ rest rfl
          have hreply := ControllerStep.fineSample (g := g) (hf := hf) (hm := hm) (A := A) (N := N)
            v vs (d.reserve v A) z
          have hdispatch := ControllerStep.dispatchFine (g := g) (hf := hf) (hm := hm)
            (A := A) (N := N) v vs d (le_of_not_gt hb) (le_of_not_gt hc)
          have hfull := (hrun.prepend hf hm A N hreply).prepend hf hm A N hdispatch
          convert hfull using 1

/-- Finite protocol branches satisfy the same uniform request bound. -/
theorem controllerTree_branch_bound (pending : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) {r : ℕ} {terminal : g.ControllerState f m X}
    (branch : ControllerProtocol.Branch (controllerTree hf hm A N pending d) r terminal) :
    r ≤ g.frontierWeight pending :=
  (controllerTree_bounded hf hm A N pending d).branch_length_le branch

/-- The realized endpoint of any finite initial-tree branch is operationally reachable. -/
theorem controllerTree_initial_branch_reachable (z : X) {r : ℕ}
    {terminal : g.ControllerState f m X}
    (branch : ControllerProtocol.Branch
      (controllerTree hf hm A N ((g.forestSeeds hf m).map g.seedAddress)
        ⟨g.origin, z, 0, [], [], []⟩) r terminal) :
    g.ControllerReachable hf hm A N z terminal :=
  ⟨2 * r + 1, controllerTree_branch_run hf hm A N _ _ branch⟩

theorem controllerTree_initial_branch_bound (z : X) {r : ℕ}
    {terminal : g.ControllerState f m X}
    (branch : ControllerProtocol.Branch
      (controllerTree hf hm A N ((g.forestSeeds hf m).map g.seedAddress)
        ⟨g.origin, z, 0, [], [], []⟩) r terminal) :
    r ≤ Fintype.card (g.PotentialAddress f m) :=
  (controllerTree_initial_bounded hf hm A N z).branch_length_le branch

end SqrtDiffusion.Algorithm.ShiftedGrid
