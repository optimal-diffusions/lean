import SqrtDiffusion.Simulation.NestedOneCoinOracle

/-!
# Literal one-coin subdivision with physical oracle traces

Each interval binds the existing `executeOracle`, shifts only the drift time,
and forwards the actual returned endpoint, including fallback. Complete local
records remain in chronological order. No acceptance outcome stops subdivision.

The definitions and semantic identities are unconditional. The physical call
bound separately requires that every shifted local time lies in the supplier's
one-call domain. It holds on every raw-reply path, without a probability law.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

abbrev SubdivisionResult (d : ℕ) := E d × List (Bool × Record d)

/-- Literal endpoint/record recursion using the original local `execute`. -/
def subdivision (d M : ℕ) (f : ℝ → E d → E d) (eta δ : ℝ) :
    ℝ → E d → List (Seed d M) → SubdivisionResult d
  | _, x, [] => (x, [])
  | a, x, q :: qs =>
      let head := execute d M (fun u y => f (a + u) y) eta δ x q
      let tail := subdivision d M f eta δ (a + δ) head.2.1 qs
      (tail.1, head :: tail.2)

/-- Bind each literal local oracle program; rejection still continues. -/
def executeSubdivisionListOracle (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta δ : ℝ) :
    ℝ → E d → List (Seed d M) → ScoreProgram (Fin d) (SubdivisionResult d)
  | _, x, [] => .done (x, [])
  | a, x, q :: qs =>
      (executeOracle d M (fun u y => drift (a + u) y) eta δ x q).bind fun head =>
        (executeSubdivisionListOracle d M drift eta δ (a + δ) head.2.1 qs).map
          (fun tail => (tail.1, head :: tail.2))

/-- Exactly the supplied `Fin k` seeds, consumed in increasing index order. -/
def executeSubdivisionOracle (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta δ a : ℝ)
    (x : E d) (q : Fin k → Seed d M) : ScoreProgram (Fin d) (SubdivisionResult d) :=
  executeSubdivisionListOracle d M drift eta δ a x (List.ofFn q)

/-- Chronological physical events from the actual local runs. The sites inside
each retained `Record` continue to use their original local nested times. -/
def subdivisionTrace (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta δ : ℝ) :
    ℝ → E d → List (Seed d M) → List (ScoreEvent (Fin d))
  | _, _, [] => []
  | a, x, q :: qs =>
      let head := run score
        (executeOracle d M (fun u y => drift (a + u) y) eta δ x q)
      head.2 ++ subdivisionTrace d M drift score eta δ (a + δ) head.1.2.1 qs

/-- Both prechecks govern cost. The later acceptance outcome does not. -/
def localSeedCalls (d M : ℕ) (δ : ℝ) (q : Seed d M) : ℕ :=
  if valid d δ (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then M else 0

/-- Static sum, independent of the state, acceptance outcomes and raw replies. -/
def subdivisionCalls (d M : ℕ) (δ : ℝ) : List (Seed d M) → ℕ
  | [] => 0
  | q :: qs => localSeedCalls d M δ q + subdivisionCalls d M δ qs

variable (d M : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
  (score : ℝ → E d → E d) (eta δ a : ℝ) (x : E d)

/-- The full run retains the first physical trace before the continuation trace. -/
theorem run_executeSubdivisionListOracle_cons (q : Seed d M) (qs : List (Seed d M)) :
    run score (executeSubdivisionListOracle d M drift eta δ a x (q :: qs)) =
      let head := run score
        (executeOracle d M (fun u y => drift (a + u) y) eta δ x q)
      let tail := run score
        (executeSubdivisionListOracle d M drift eta δ (a + δ) head.1.2.1 qs)
      ((tail.1.1, head.1 :: tail.1.2), head.2 ++ tail.2) := by
  simp only [executeSubdivisionListOracle, run_bind, run_map]

/-- Both the pure local `execute` recursion and the physical trace are preserved. -/
theorem run_executeSubdivisionListOracle (qs : List (Seed d M)) :
    run score (executeSubdivisionListOracle d M drift eta δ a x qs) =
      (subdivision d M (fun u y => (run score (drift u y)).1) eta δ a x qs,
       subdivisionTrace d M drift score eta δ a x qs) := by
  induction qs generalizing a x with
  | nil => rfl
  | cons q qs ih =>
      simp only [run_executeSubdivisionListOracle_cons, ih, subdivision,
        subdivisionTrace, run_executeOracle]

theorem run_executeSubdivisionOracle (k : ℕ) (q : Fin k → Seed d M) :
    run score (executeSubdivisionOracle d M k drift eta δ a x q) =
      (subdivision d M (fun u y => (run score (drift u y)).1) eta δ a x (List.ofFn q),
       subdivisionTrace d M drift score eta δ a x (List.ofFn q)) :=
  run_executeSubdivisionListOracle d M drift score eta δ a x (List.ofFn q)

/-- This total-program boundary case has no horizon or division premise. -/
@[simp] theorem executeSubdivisionOracle_zero (q : Fin 0 → Seed d M) :
    executeSubdivisionOracle d M 0 drift eta δ a x q = .done (x, []) := by
  simp only [executeSubdivisionOracle, List.ofFn_zero, executeSubdivisionListOracle]

@[simp] theorem subdivision_records_length (f : ℝ → E d → E d)
    (qs : List (Seed d M)) :
    (subdivision d M f eta δ a x qs).2.length = qs.length := by
  induction qs generalizing a x with
  | nil => rfl
  | cons q qs ih => simp only [subdivision, List.length_cons, ih]

/-- Every supplied interval contributes its complete record, including fallback. -/
@[simp] theorem executeSubdivisionOracle_records_length (k : ℕ) (q : Fin k → Seed d M) :
    (run score (executeSubdivisionOracle d M k drift eta δ a x q)).1.2.length = k := by
  rw [run_executeSubdivisionOracle]
  simp only [subdivision_records_length, List.length_ofFn]

theorem subdivisionCalls_le (qs : List (Seed d M)) :
    subdivisionCalls d M δ qs ≤ qs.length * M := by
  induction qs with
  | nil => simp only [subdivisionCalls, List.length_nil, Nat.zero_mul, le_refl]
  | cons q qs ih =>
      have hh : localSeedCalls d M δ q ≤ M := by
        unfold localSeedCalls
        split_ifs <;> omega
      simp only [subdivisionCalls, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The exact physical instruction count holds for all possible raw replies. -/
theorem executeSubdivisionListOracle_exactCalls (qs : List (Seed d M))
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hend : a + (qs.length : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (subdivisionCalls d M δ qs)
      (executeSubdivisionListOracle d M drift eta δ a x qs) := by
  induction qs generalizing a x with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
      have htail : a + δ + (qs.length : ℝ) * δ ≤ H := by
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          add_assoc, add_left_comm, add_comm] using hend
      have hnonneg : 0 ≤ (qs.length : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
      have hlocal : ∀ u ∈ Icc (0 : ℝ) δ, ∀ y,
          ExactCalls 1 (drift (a + u) y) := by
        intro u hu y
        exact hc (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ y
      have hh := executeOracle_exactCalls d M (fun u y => drift (a + u) y) eta δ x q hlocal
      exact hh.bind _ (fun head =>
        (ih (a + δ) head.2.1 (by linarith) htail).map _)

theorem executeSubdivisionOracle_exactCalls (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (subdivisionCalls d M δ (List.ofFn q))
      (executeSubdivisionOracle d M k drift eta δ a x q) := by
  apply executeSubdivisionListOracle_exactCalls d M drift eta δ a x (List.ofFn q) H hδ ha
  · simpa only [List.length_ofFn] using hend
  · exact hc

theorem executeSubdivisionOracle_replies_length_le (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (executeSubdivisionOracle d M k drift eta δ a x q) out trace) :
    trace.length ≤ k * M := by
  rw [(executeSubdivisionOracle_exactCalls d M drift eta δ a x k q H hδ ha hend hc).replies_length hr]
  simpa only [List.length_ofFn] using subdivisionCalls_le d M δ (List.ofFn q)

theorem executeSubdivisionOracle_calls_le (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    (run score (executeSubdivisionOracle d M k drift eta δ a x q)).2.length ≤ k * M :=
  executeSubdivisionOracle_replies_length_le d M drift eta δ a x k q H hδ ha hend hc
    (run_replies score _)

/-- Zero depth makes no physical calls even outside every supplier time gate.
The literal leaf/coin/fallback output is still computed. -/
theorem executeSubdivisionListOracle_zero_depth_exactCalls
    (qs : List (Seed d 0)) :
    ExactCalls 0 (executeSubdivisionListOracle d 0 drift eta δ a x qs) := by
  induction qs generalizing a x with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
      have hh : ExactCalls 0
          (executeOracle d 0 (fun u y => drift (a + u) y) eta δ x q) := by
        unfold executeOracle
        split_ifs
        · simp only [List.ofFn_zero, skeletonOracle]
          exact (ExactCalls.done _).map _
        · exact ExactCalls.done _
      exact hh.bind _ (fun head => (ih (a + δ) head.2.1).map _)

theorem executeSubdivisionOracle_zero_depth_exactCalls (k : ℕ)
    (q : Fin k → Seed d 0) :
    ExactCalls 0 (executeSubdivisionOracle d 0 k drift eta δ a x q) :=
  executeSubdivisionListOracle_zero_depth_exactCalls d drift eta δ a x (List.ofFn q)

end SqrtDiffusion.Simulation.OneCoin
