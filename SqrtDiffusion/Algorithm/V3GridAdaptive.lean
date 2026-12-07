import SqrtDiffusion.Algorithm.V3Grid

/-! # The adaptive refinement on the v3 grid: the deterministic count before the first exception

`docs/implementation/V3-grid.md`; `top_down_proof.tex`, Section 3.1 (the budget rule) and the proof of
`prop:count`, paragraph *The count before the first exception*.

The potential intervals of a `V3Grid` are the boundary intervals and the coarse intervals `⟨i, n⟩`.  A
*virtual failure* is a predicate `vf` on the coarse potential intervals (in the document: a function of the
exact diffusion).  `V3Grid.failCount vf i = F_h`, `h = h_i`, is the number of coarse potential intervals of
depth `i` with a virtual failure, and `Q_good = W_0 + 2 A_loc Σ_h F_h`, `W_0 = A_loc · (number of intervals of
the initial partition)`.

The adaptive loop is abstracted by `V3AdaptiveHistory`: the list of executed coarse steps, the list of executed
boundary steps, and the predicate of executed rejections.  The three combinatorial facts of the proof are the
fields of `V3AdaptiveHistory.Valid`:

* every executed coarse step occurs at a potential interval, at most once (`steps_potential`, `steps_nodup`),
  and an executed step of positive depth is a child of an executed rejected interval (`parent_rejected`);
  this is the dyadic rule (a rejection at length `h > 2h_f` replaces the interval by its two halves);
* a rejection occurs at a length `h > 2h_f` (`no_reject_below_two_hF`, `lem:last-coarse-acceptance`);
* a rejection occurs at an interval with a virtual failure (`rejection_virtual`, `lem:rejection`).

Nothing about the approximate program, the randomness or the tests enters.  `reservations_le` is the
count `#reservations ≤ #initial intervals + 2 · #(potential intervals with a virtual failure)`.
-/

noncomputable section
open Finset
open scoped Classical

namespace SqrtDiffusion.Algorithm

namespace V3Grid

variable (G : V3Grid)

/-- `F_h`: the number of coarse potential intervals of depth `i` (length `h = h_c/2^i`) with a virtual failure. -/
def failCount (vf : (Σ _ : ℕ, ℕ) → Prop) (i : ℕ) : ℕ :=
  ((range (G.rootCount * 2 ^ i)).filter (fun n => vf ⟨i, n⟩)).card

/-- `Σ_h F_h`, the sum over the coarse lengths `h_c/2^i > h_f`. -/
def failTotal (vf : (Σ _ : ℕ, ℕ) → Prop) : ℕ :=
  ∑ i ∈ range G.fineDepth, G.failCount vf i

/-- The set of coarse potential intervals with a virtual failure. -/
def failSet (vf : (Σ _ : ℕ, ℕ) → Prop) : Finset (Σ _ : ℕ, ℕ) :=
  (range G.fineDepth).sigma fun i => (range (G.rootCount * 2 ^ i)).filter (fun n => vf ⟨i, n⟩)

theorem mem_failSet {vf : (Σ _ : ℕ, ℕ) → Prop} {p : Σ _ : ℕ, ℕ} :
    p ∈ G.failSet vf ↔ p ∈ G.coarse ∧ vf p := by
  obtain ⟨i, n⟩ := p
  simp [failSet, coarse, Finset.mem_sigma, and_assoc]

theorem failTotal_eq_card (vf : (Σ _ : ℕ, ℕ) → Prop) : G.failTotal vf = (G.failSet vf).card := by
  simp [failTotal, failCount, failSet, Finset.card_sigma]

/-- `F_h ≤ rootCount · 2^i ≤ L_u / h`: the deterministic half of `eq:virtual-failures` (with `C = 1`). -/
theorem failCount_le (vf : (Σ _ : ℕ, ℕ) → Prop) (i : ℕ) :
    G.failCount vf i ≤ G.rootCount * 2 ^ i :=
  (card_filter_le _ _).trans (card_range _).le

theorem failCount_le_span (vf : (Σ _ : ℕ, ℕ) → Prop) (i : ℕ) :
    (G.failCount vf i : ℝ) ≤ G.span / G.mesh i :=
  (Nat.cast_le.2 (G.failCount_le vf i)).trans (G.coarse_depth_count_le i)

/-- The number of intervals of the initial partition times the allowance `A_loc`: `W_0`. -/
def W0 (A : ℝ) : ℝ := A * G.initialCount

/-- `Q_good = W_0 + 2 A_loc Σ_h F_h`. -/
def Qgood (A : ℝ) (vf : (Σ _ : ℕ, ℕ) → Prop) : ℝ := G.W0 A + 2 * A * G.failTotal vf

end V3Grid

/-! ### The abstract history of an execution -/

/-- A finite history: the executed coarse steps (in order), the executed boundary steps, and the predicate of
the executed coarse steps that were rejected. -/
structure V3AdaptiveHistory where
  coarseSteps : List (Σ _ : ℕ, ℕ)
  boundarySteps : List ℕ
  rejected : (Σ _ : ℕ, ℕ) → Prop

namespace V3AdaptiveHistory

/-- The number of reservations: one per executed local step, rejected steps included. -/
def reservations (H : V3AdaptiveHistory) : ℕ := H.coarseSteps.length + H.boundarySteps.length

/-- The query count of the budget rule: `A_loc` per reservation. -/
def queryCount (H : V3AdaptiveHistory) (A : ℝ) : ℝ := A * H.reservations

/-- The properties of an execution before the first exception used in the count. -/
structure Valid (G : V3Grid) (H : V3AdaptiveHistory) (vf : (Σ _ : ℕ, ℕ) → Prop) : Prop where
  /-- Every executed coarse step occurs at a potential interval ... -/
  steps_potential : ∀ p ∈ H.coarseSteps, p ∈ G.coarse
  /-- ... at most once. -/
  steps_nodup : H.coarseSteps.Nodup
  boundary_potential : ∀ b ∈ H.boundarySteps, b < G.boundaryCount
  boundary_nodup : H.boundarySteps.Nodup
  /-- The dyadic rule: an executed coarse step of positive depth is a half of an executed rejected interval. -/
  parent_rejected : ∀ p ∈ H.coarseSteps, 0 < p.1 →
    V3Grid.parent p ∈ H.coarseSteps ∧ H.rejected (V3Grid.parent p)
  /-- Rejected intervals are executed ones. -/
  rejected_executed : ∀ p, H.rejected p → p ∈ H.coarseSteps
  /-- `lem:last-coarse-acceptance`: no coarse step of length `≤ 2h_f` is rejected. -/
  no_reject_below_two_hF : ∀ p, H.rejected p → 2 * G.hF < G.mesh p.1
  /-- `lem:rejection`: a rejection occurs at an interval with a virtual failure. -/
  rejection_virtual : ∀ p, H.rejected p → vf p

variable {G : V3Grid}

/-- The executed coarse steps of depth zero are among the `rootCount` root intervals. -/
theorem card_roots_le {H : V3AdaptiveHistory} {vf : (Σ _ : ℕ, ℕ) → Prop} (hV : H.Valid G vf) :
    (H.coarseSteps.toFinset.filter (fun p => p.1 = 0)).card ≤ G.rootCount := by
  have : (H.coarseSteps.toFinset.filter (fun p => p.1 = 0)).card ≤ (range G.rootCount).card := by
    apply Finset.card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp
      have h := (G.mem_coarse.1 (hV.steps_potential p hp.1)).2
      rw [hp.2] at h
      rw [Finset.mem_coe, Finset.mem_range]
      simpa using h
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp hq
      obtain ⟨i, n⟩ := p
      obtain ⟨j, m⟩ := q
      dsimp only at hp hq hpq
      rw [hp.2, hq.2] at *
      rw [hpq]
  simpa using this

/-- Each executed non-root coarse step is determined by its rejected parent and one bit. -/
theorem card_nonroots_le {H : V3AdaptiveHistory} {vf : (Σ _ : ℕ, ℕ) → Prop} (hV : H.Valid G vf) :
    (H.coarseSteps.toFinset.filter (fun p => ¬ p.1 = 0)).card ≤
      2 * (H.coarseSteps.toFinset.filter H.rejected).card := by
  have h1 : (H.coarseSteps.toFinset.filter (fun p => ¬ p.1 = 0)).card ≤
      ((H.coarseSteps.toFinset.filter H.rejected) ×ˢ (univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (V3Grid.parent p, decide (p.2 % 2 = 1)))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have h := hV.parent_rejected p hp1 (Nat.pos_of_ne_zero hp2)
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, List.mem_toFinset]
      exact ⟨h, Finset.mem_univ _⟩
    · intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp hq
      obtain ⟨i, n⟩ := p
      obtain ⟨j, m⟩ := q
      dsimp only at hp hq hpq
      simp only [V3Grid.parent, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, decide_eq_decide] at hpq
      obtain ⟨⟨h1, h2⟩, h3⟩ := hpq
      have hi : i = j := by omega
      subst hi
      have hn : n = m := by omega
      subst hn
      rfl
  simpa [Finset.card_product, mul_comm] using h1

/-- **The count before the first exception** (proof of `prop:count`, second paragraph): every reservation
belongs to the initial partition or is one of the two children of a rejected potential interval with a
virtual failure, so that `#reservations ≤ #initial intervals + 2 Σ_h F_h`. -/
theorem reservations_le {H : V3AdaptiveHistory} {vf : (Σ _ : ℕ, ℕ) → Prop} (hV : H.Valid G vf) :
    H.reservations ≤ G.initialCount + 2 * G.failTotal vf := by
  have hcard : H.coarseSteps.toFinset.card = H.coarseSteps.length :=
    List.toFinset_card_of_nodup hV.steps_nodup
  have hbd : H.boundarySteps.length ≤ G.boundaryCount := by
    have h1 : H.boundarySteps.toFinset.card = H.boundarySteps.length :=
      List.toFinset_card_of_nodup hV.boundary_nodup
    have h2 : H.boundarySteps.toFinset ⊆ range G.boundaryCount := by
      intro b hb
      exact mem_range.2 (hV.boundary_potential b (List.mem_toFinset.1 hb))
    have := Finset.card_le_card h2
    simpa [h1] using this
  have hsplit := Finset.card_filter_add_card_filter_not (s := H.coarseSteps.toFinset)
    (fun p : Σ _ : ℕ, ℕ => p.1 = 0)
  have hrej : (H.coarseSteps.toFinset.filter H.rejected).card ≤ G.failTotal vf := by
    rw [G.failTotal_eq_card]
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset] at hp
    exact G.mem_failSet.2 ⟨hV.steps_potential p hp.1, hV.rejection_virtual p hp.2⟩
  have h1 := card_roots_le hV
  have h2 := card_nonroots_le hV
  unfold V3AdaptiveHistory.reservations V3Grid.initialCount
  omega

end V3AdaptiveHistory

namespace V3Grid
variable {G : V3Grid}

/-- `query count ≤ Q_good` (proof of `prop:count`): the query count of the budget rule is at most
`W_0 + 2 A_loc Σ_h F_h`. -/
theorem queryCount_le_Qgood {H : V3AdaptiveHistory} {vf : (Σ _ : ℕ, ℕ) → Prop}
    (hV : H.Valid G vf) {A : ℝ} (hA : 0 ≤ A) : H.queryCount A ≤ G.Qgood A vf := by
  have h := V3AdaptiveHistory.reservations_le hV
  have h' : (H.reservations : ℝ) ≤ (G.initialCount : ℝ) + 2 * (G.failTotal vf : ℝ) := by
    exact_mod_cast h
  unfold V3AdaptiveHistory.queryCount Qgood W0
  nlinarith

end V3Grid

namespace V3Grid

/-- The history in which every interval of the initial partition is executed and accepted. -/
def allAccepted (G : V3Grid) : V3AdaptiveHistory where
  coarseSteps := (List.range G.rootCount).map fun n => (⟨0, n⟩ : Σ _ : ℕ, ℕ)
  boundarySteps := List.range G.boundaryCount
  rejected := fun _ => False

/-- The hypotheses of `V3AdaptiveHistory.Valid` are satisfiable: the all-accepted history is valid (with no
virtual failure needed), and its number of reservations is exactly the number of initial intervals, so
`reservations_le` is attained. -/
theorem allAccepted_valid (G : V3Grid) (vf : (Σ _ : ℕ, ℕ) → Prop) :
    (G.allAccepted).Valid G vf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [allAccepted, List.mem_map, List.mem_range] at hp
    obtain ⟨n, hn, rfl⟩ := hp
    exact (G.mem_coarse_zero_iff n).2 ((G.lt_rootCount_iff n).1 hn)
  · simp only [allAccepted]
    exact (List.nodup_range).map (fun a b h => by simpa using h)
  · intro b hb
    simpa [allAccepted] using hb
  · exact List.nodup_range
  · intro p hp h0
    simp only [allAccepted, List.mem_map, List.mem_range] at hp
    obtain ⟨n, hn, rfl⟩ := hp
    simp at h0
  · intro p hp; exact hp.elim
  · intro p hp; exact hp.elim
  · intro p hp; exact hp.elim

theorem allAccepted_reservations (G : V3Grid) :
    (G.allAccepted).reservations = G.initialCount := by
  simp [allAccepted, V3AdaptiveHistory.reservations, initialCount]

end V3Grid

end SqrtDiffusion.Algorithm
