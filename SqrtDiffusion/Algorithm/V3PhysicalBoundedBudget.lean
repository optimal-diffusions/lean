import SqrtDiffusion.Simulation.NestedOneCoinBudget
import SqrtDiffusion.Simulation.PhysicalTimeSubdivisionProgram

/-!
# Physical-time budget for the equal-block bounded-drift sampler

`thm:bounded-drift` partitions the *physical* interval `[0,h]` into `k` equal
blocks, with

  `r = β^2*h/η`,  `p = C(1+log(C(1+r)/ε))`,  `k = max{1,⌈C*r*p⌉}`,  `m = ⌈C*p⌉`,

and charges at most `C[p+r*p^2]` evaluations of the drift.

The scalar budget lemmas of `Simulation.NestedOneCoinBudget` are stated for an
abstract horizon `H`, so they are reused verbatim at `H := h`.  Nothing in the
counts `physBlockCount`, `physDepth`, `physMomentOrder`, nor in the deterministic
evaluation bound below, refers to the damping `alpha` or to any transformed
clock: the damping enters only the Gaussian reference inside
`PhysicalTime.equalBlocksProgram`, never the budget.  This is exactly the
uniformity in `α` asserted by `thm:bounded-drift`.

This module is a thin adapter.  It adds no new mathematics: every scalar
inequality is an instance of an already proved statement, and every count
identity is an instance of a count lemma of
`Simulation.PhysicalTimeSubdivisionProgram`.

The accumulated-error clause is the same scalar arithmetic expression as in the
normalized-clock development; it is not an output-law assertion.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E Seed valid)
open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-! ## Scalar budget at the physical horizon -/

/-- Number of equal physical blocks of `[0,h]`, namely `max 1 ⌈C*(β^2*h/η)*p⌉`. -/
abbrev physBlockCount (C β eta h p : ℝ) : ℕ := OneCoin.subdivisionCount C β eta h p

/-- Parametrix truncation depth `⌈C*p⌉`, the per-block number of evaluations. -/
abbrev physDepth (C p : ℝ) : ℕ := OneCoin.truncationDepth C p

/-- Moment order `C*(1+log(C*(1+β^2*h/η)/ε))` at the physical horizon. -/
abbrev physMomentOrder (C β eta h ε : ℝ) : ℝ := OneCoin.sourceMomentOrder C β eta h ε

theorem physBlockCount_literal (C β eta h p : ℝ) (heta : eta ≠ 0) :
    physBlockCount C β eta h p = max 1 ⌈C * (β ^ 2 * h / eta) * p⌉₊ :=
  OneCoin.subdivisionCount_literal C β eta h p heta

theorem physDepth_literal (C p : ℝ) : physDepth C p = ⌈C * p⌉₊ := rfl

theorem physMomentOrder_literal (C β eta h ε : ℝ) (heta : eta ≠ 0) :
    physMomentOrder C β eta h ε = C * (1 + Real.log (C * (1 + β ^ 2 * h / eta) / ε)) :=
  OneCoin.sourceMomentOrder_literal C β eta h ε heta

theorem physBlockCount_pos (C β eta h p : ℝ) : 0 < physBlockCount C β eta h p :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_driftSubdivisionCount _ _ _ _)

theorem physBlockCount_cast_pos (C β eta h p : ℝ) :
    (0 : ℝ) < (physBlockCount C β eta h p : ℝ) :=
  Nat.cast_pos.mpr (physBlockCount_pos C β eta h p)

/-- The prescribed moment order is admissible as a free moment exponent. -/
theorem physMomentOrder_ge_two (C β eta h ε : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hε : 0 < ε) (hεhi : ε < 1/4) :
    2 ≤ physMomentOrder C β eta h ε :=
  driftSourceMomentOrder_ge_two (β := β / eta) hC (mul_pos heta hh) hε hεhi

/-- Both local numerical gates hold for the physical block width `h/k`. -/
theorem phys_local_gates (C β eta h p : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hp : 2 ≤ p) :
    0 < h / (physBlockCount C β eta h p : ℝ) ∧
      β ^ 2 * (h / (physBlockCount C β eta h p : ℝ)) / eta * p ≤ 1 / 50 ∧
      (β / eta) ^ 2 * (eta * (h / (physBlockCount C β eta h p : ℝ))) * 2 ≤ 1 / 128 :=
  OneCoin.subdivision_local_gates C β eta h p hC heta hh hp

/-- The deterministic polynomial scale `C[p+(β^2*h/η)p^2]` of `thm:bounded-drift`. -/
theorem phys_depth_product_bound (C β eta h p : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hp : 2 ≤ p) :
    (physBlockCount C β eta h p : ℝ) * (physDepth C p : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 :=
  OneCoin.subdivision_depth_product_bound C β eta h p hC heta hh hp

/-- The scalar accumulated-error expression at the physical horizon. -/
theorem phys_accumulated_error (C β eta h ε : ℝ)
    (hC : 512 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hε : 0 < ε) (hεhi : ε < 1/4) :
    (physBlockCount C β eta h (physMomentOrder C β eta h ε) : ℝ) *
        (8 * ((1/2 : ℝ) ^ physDepth C (physMomentOrder C β eta h ε)) ^ 2 +
          8 * (2 : ℝ) ^ (-physMomentOrder C β eta h ε - 2)) ≤ ε ^ 2 :=
  OneCoin.source_accumulated_error C β eta h ε hC heta hh hε hεhi

/-! ## The prescribed equal-block program -/

/-- Seeds for the prescribed physical subdivision: `k` seeds of depth `m`. -/
abbrev PhysPrescribedSeeds (d : ℕ) (C β eta h p : ℝ) :=
  Fin (physBlockCount C β eta h p) → Seed d (physDepth C p)

/-- `equalBlocksProgram` at the prescribed block count and truncation depth.
The damping `alpha` enters only the Gaussian reference, not the budget. -/
def physPrescribedProgram (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h p : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h p) :
    ScoreProgram (Fin d) (SubdivisionResult d) :=
  equalBlocksProgram d (physDepth C p) (physBlockCount C β eta h p)
    drift eta alpha h gamma x q

theorem physPrescribedProgram_eq (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h p : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h p) :
    physPrescribedProgram d drift eta alpha gamma C β h p x q =
      executeSubdivisionOracle d (physDepth C p) (physBlockCount C β eta h p)
        drift eta alpha (h / (physBlockCount C β eta h p : ℝ)) gamma 0 x q := rfl

/-- Every block keeps its local record, whatever the acceptance outcomes. -/
theorem physPrescribed_records_length (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d)
    (C β h p : ℝ) (x : E d) (q : PhysPrescribedSeeds d C β eta h p) :
    (run score (physPrescribedProgram d drift eta alpha gamma C β h p x q)).1.2.length =
      physBlockCount C β eta h p :=
  equalBlocksProgram_records_length d (physDepth C p) (physBlockCount C β eta h p)
    drift score eta alpha h gamma x q

/-- The exact deterministic count on every raw-reply path. -/
theorem physPrescribed_exactCalls (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h p : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h p) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (subdivisionCalls d (physDepth C p)
        (h / (physBlockCount C β eta h p : ℝ)) (List.ofFn q))
      (physPrescribedProgram d drift eta alpha gamma C β h p x q) :=
  equalBlocksProgram_exactCalls d (physDepth C p) (physBlockCount C β eta h p)
    drift eta alpha h gamma x q (physBlockCount_pos C β eta h p) hh hc

/-- The raw count is at most `k*m`, before any scalar simplification. -/
theorem physPrescribed_replies_length_le (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h p : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h p) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (physPrescribedProgram d drift eta alpha gamma C β h p x q) out trace) :
    trace.length ≤ physBlockCount C β eta h p * physDepth C p :=
  equalBlocksProgram_replies_length_le d (physDepth C p) (physBlockCount C β eta h p)
    drift eta alpha h gamma x q (physBlockCount_pos C β eta h p) hh hc hr

/-- On the original prechecks every allocated depth is spent: exactly `k*m`. -/
theorem physPrescribed_calls_eq_of_valid (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d)
    (C β h p : ℝ) (x : E d) (q : PhysPrescribedSeeds d C β eta h p) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    (hv : ∀ i, valid d (h / (physBlockCount C β eta h p : ℝ)) (List.ofFn (q i).1) ∧
      gaussianCoinValid (q i).2.2.1) :
    (run score (physPrescribedProgram d drift eta alpha gamma C β h p x q)).2.length =
      physBlockCount C β eta h p * physDepth C p :=
  equalBlocksProgram_calls_eq_of_valid d (physDepth C p) (physBlockCount C β eta h p)
    drift score eta alpha h gamma x q (physBlockCount_pos C β eta h p) hh hc hv

/-- The physical deterministic evaluation bound of `thm:bounded-drift`,
on every raw-reply path.  No damping and no transformed clock appear. -/
theorem physPrescribed_replies_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h p : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h p)
    (hC : 128 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hp : 2 ≤ p)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (physPrescribedProgram d drift eta alpha gamma C β h p x q) out trace) :
    (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 := by
  have hcount := physPrescribed_replies_length_le d drift eta alpha gamma C β h p x q
    hh.le hc hr
  have hreal : (trace.length : ℝ) ≤
      (physBlockCount C β eta h p : ℝ) * (physDepth C p : ℝ) := by exact_mod_cast hcount
  exact hreal.trans (phys_depth_product_bound C β eta h p hC heta hh hp)

theorem physPrescribed_calls_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d)
    (C β h p : ℝ) (x : E d) (q : PhysPrescribedSeeds d C β eta h p)
    (hC : 128 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hp : 2 ≤ p)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    ((run score (physPrescribedProgram d drift eta alpha gamma C β h p x q)).2.length : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 :=
  physPrescribed_replies_bound d drift eta alpha gamma C β h p x q hC heta hh hp hc
    (run_replies score _)

/-! ## The prescribed moment order -/

/-- The prescribed moment order appears in both the seed type and the program. -/
theorem source_physPrescribed_replies_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h ε : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h (physMomentOrder C β eta h ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (physPrescribedProgram d drift eta alpha gamma C β h
      (physMomentOrder C β eta h ε) x q) out trace) :
    let p := physMomentOrder C β eta h ε
    (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 := by
  have hC128 : 128 ≤ C := by linarith
  exact physPrescribed_replies_bound d drift eta alpha gamma C β h _ x q hC128 heta hh
    (physMomentOrder_ge_two C β eta h ε hC128 heta hh hε hεhi) hc hr

/-- The target deterministic evaluation-count bound at the prescribed budget. -/
theorem source_physPrescribed_calls_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d)
    (C β h ε : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h (physMomentOrder C β eta h ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    let p := physMomentOrder C β eta h ε
    ((run score (physPrescribedProgram d drift eta alpha gamma C β h p x q)).2.length : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 :=
  source_physPrescribed_replies_bound d drift eta alpha gamma C β h ε x q hC heta hh
    hε hεhi hc (run_replies score _)

/-- Operational physical receipt: admissible moment order, both local gates, the
physical evaluation bound and the inherited scalar accumulated-error expression.
The last clause is arithmetic, not a sampler-law claim. -/
theorem source_physPrescribed_budget (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (C β h ε : ℝ) (x : E d)
    (q : PhysPrescribedSeeds d C β eta h (physMomentOrder C β eta h ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hh : 0 < h) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (physPrescribedProgram d drift eta alpha gamma C β h
      (physMomentOrder C β eta h ε) x q) out trace) :
    let p := physMomentOrder C β eta h ε
    let k := physBlockCount C β eta h p
    let m := physDepth C p
    let δ := h / (k : ℝ)
    2 ≤ p ∧ 0 < δ ∧ β ^ 2 * δ / eta * p ≤ 1/50 ∧
      (β / eta) ^ 2 * (eta * δ) * 2 ≤ 1/128 ∧
      (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * h / eta) * p ^ 2 ∧
      (k : ℝ) * (8 * ((1/2 : ℝ) ^ m) ^ 2 + 8 * (2 : ℝ) ^ (-p-2)) ≤ ε ^ 2 := by
  have hC128 : 128 ≤ C := by linarith
  have hp := physMomentOrder_ge_two C β eta h ε hC128 heta hh hε hεhi
  have hg := phys_local_gates C β eta h _ hC128 heta hh hp
  exact ⟨hp, hg.1, hg.2.1, hg.2.2,
    source_physPrescribed_replies_bound d drift eta alpha gamma C β h ε x q hC heta hh
      hε hεhi hc hr,
    phys_accumulated_error C β eta h ε hC heta hh hε hεhi⟩

end SqrtDiffusion.Simulation.PhysicalTime
