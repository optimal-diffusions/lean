import SqrtDiffusion.Simulation.PhysicalTimeNestedProgram

/-!
# Equal-physical-block execution with complete raw traces

Fan's original delivery was an uncompiled source draft. This integration candidate
has been strictly compiled against the pinned closure; see its verification record.
Same frozen pin and scope limits as PhysicalTimeNestedProgram.
No active algorithm or law is changed.

Each interval binds the existing `executeOracle`, shifts the drift time and re-centers the guide,
and forwards the actual returned endpoint, including fallback. Complete local
records remain in chronological order. No acceptance outcome stops subdivision.

The definitions and semantic identities are unconditional. The physical call
bound separately requires that every shifted local time lies in the supplier's
one-call domain. It holds on every raw-reply path, without a probability law.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E Site StepSeed Record Seed valid acceptance)
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

/-- Physical reference mean conditional on the actual current endpoint. -/
def blockGuide (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (u : ℝ) : E d :=
  gamma (a + u) + Real.exp (-alpha*u) • (x - gamma a)

@[simp] theorem blockGuide_zero (d : ℕ) (alpha : ℝ)
    (gamma : ℝ → E d) (a : ℝ) (x : E d) :
    blockGuide d alpha gamma a x 0 = x := by
  simp [blockGuide]

abbrev SubdivisionResult (d : ℕ) := E d × List (Bool × Record d)

/-- Literal endpoint/record recursion using the original local `execute`. -/
def subdivision (d M : ℕ) (f : ℝ → E d → E d) (eta alpha δ : ℝ) (gamma : ℝ → E d) :
    ℝ → E d → List (Seed d M) → SubdivisionResult d
  | _, x, [] => (x, [])
  | a, x, q :: qs =>
      let head := execute d M (fun u y => f (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q
      let tail := subdivision d M f eta alpha δ gamma (a + δ) head.2.1 qs
      (tail.1, head :: tail.2)

/-- Bind each literal local oracle program; rejection still continues. -/
def executeSubdivisionListOracle (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta alpha δ : ℝ) (gamma : ℝ → E d) :
    ℝ → E d → List (Seed d M) → ScoreProgram (Fin d) (SubdivisionResult d)
  | _, x, [] => .done (x, [])
  | a, x, q :: qs =>
      (executeOracle d M (fun u y => drift (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q).bind fun head =>
        (executeSubdivisionListOracle d M drift eta alpha δ gamma (a + δ) head.2.1 qs).map
          (fun tail => (tail.1, head :: tail.2))

/-- Exactly the supplied `Fin k` seeds, consumed in increasing index order. -/
def executeSubdivisionOracle (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta alpha δ : ℝ) (gamma : ℝ → E d) (a : ℝ)
    (x : E d) (q : Fin k → Seed d M) : ScoreProgram (Fin d) (SubdivisionResult d) :=
  executeSubdivisionListOracle d M drift eta alpha δ gamma a x (List.ofFn q)

/-- Chronological physical events from the actual local runs. The sites inside
each retained `Record` continue to use their original local nested times. -/
def subdivisionTrace (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha δ : ℝ) (gamma : ℝ → E d) :
    ℝ → E d → List (Seed d M) → List (ScoreEvent (Fin d))
  | _, _, [] => []
  | a, x, q :: qs =>
      let head := run score
        (executeOracle d M (fun u y => drift (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q)
      head.2 ++ subdivisionTrace d M drift score eta alpha δ gamma (a + δ) head.1.2.1 qs

/-- Both prechecks govern cost. The later acceptance outcome does not. -/
def localSeedCalls (d M : ℕ) (δ : ℝ) (q : Seed d M) : ℕ :=
  if valid d δ (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then M else 0

/-- Static sum, independent of the state, acceptance outcomes and raw replies. -/
def subdivisionCalls (d M : ℕ) (δ : ℝ) : List (Seed d M) → ℕ
  | [] => 0
  | q :: qs => localSeedCalls d M δ q + subdivisionCalls d M δ qs

variable (d M : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
  (score : ℝ → E d → E d) (eta alpha δ : ℝ) (gamma : ℝ → E d) (a : ℝ) (x : E d)

/-- The full run retains the first physical trace before the continuation trace. -/
theorem run_executeSubdivisionListOracle_cons (q : Seed d M) (qs : List (Seed d M)) :
    run score (executeSubdivisionListOracle d M drift eta alpha δ gamma a x (q :: qs)) =
      let head := run score
        (executeOracle d M (fun u y => drift (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q)
      let tail := run score
        (executeSubdivisionListOracle d M drift eta alpha δ gamma (a + δ) head.1.2.1 qs)
      ((tail.1.1, head.1 :: tail.1.2), head.2 ++ tail.2) := by
  simp only [executeSubdivisionListOracle, run_bind, run_map]

/-- Both the pure local `execute` recursion and the physical trace are preserved. -/
theorem run_executeSubdivisionListOracle (qs : List (Seed d M)) :
    run score (executeSubdivisionListOracle d M drift eta alpha δ gamma a x qs) =
      (subdivision d M (fun u y => (run score (drift u y)).1) eta alpha δ gamma a x qs,
       subdivisionTrace d M drift score eta alpha δ gamma a x qs) := by
  induction qs generalizing a x with
  | nil => rfl
  | cons q qs ih =>
      simp only [run_executeSubdivisionListOracle_cons, ih, subdivision,
        subdivisionTrace, run_executeOracle]

theorem run_executeSubdivisionOracle (k : ℕ) (q : Fin k → Seed d M) :
    run score (executeSubdivisionOracle d M k drift eta alpha δ gamma a x q) =
      (subdivision d M (fun u y => (run score (drift u y)).1) eta alpha δ gamma a x (List.ofFn q),
       subdivisionTrace d M drift score eta alpha δ gamma a x (List.ofFn q)) :=
  run_executeSubdivisionListOracle d M drift score eta alpha δ gamma a x (List.ofFn q)

/-- This total-program boundary case has no horizon or division premise. -/
@[simp] theorem executeSubdivisionOracle_zero (q : Fin 0 → Seed d M) :
    executeSubdivisionOracle d M 0 drift eta alpha δ gamma a x q = .done (x, []) := by
  simp only [executeSubdivisionOracle, List.ofFn_zero, executeSubdivisionListOracle]

@[simp] theorem subdivision_records_length (f : ℝ → E d → E d)
    (qs : List (Seed d M)) :
    (subdivision d M f eta alpha δ gamma a x qs).2.length = qs.length := by
  induction qs generalizing a x with
  | nil => rfl
  | cons q qs ih => simp only [subdivision, List.length_cons, ih]

/-- Every supplied interval contributes its complete record, including fallback. -/
@[simp] theorem executeSubdivisionOracle_records_length (k : ℕ) (q : Fin k → Seed d M) :
    (run score (executeSubdivisionOracle d M k drift eta alpha δ gamma a x q)).1.2.length = k := by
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
      (executeSubdivisionListOracle d M drift eta alpha δ gamma a x qs) := by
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
      have hh := executeOracle_exactCalls d M (fun u y => drift (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q hlocal
      exact hh.bind _ (fun head =>
        (ih (a + δ) head.2.1 (by linarith) htail).map _)

theorem executeSubdivisionOracle_exactCalls (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (subdivisionCalls d M δ (List.ofFn q))
      (executeSubdivisionOracle d M k drift eta alpha δ gamma a x q) := by
  apply executeSubdivisionListOracle_exactCalls d M drift eta alpha δ gamma a x (List.ofFn q) H hδ ha
  · simpa only [List.length_ofFn] using hend
  · exact hc

theorem executeSubdivisionOracle_replies_length_le (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (executeSubdivisionOracle d M k drift eta alpha δ gamma a x q) out trace) :
    trace.length ≤ k * M := by
  rw [(executeSubdivisionOracle_exactCalls d M drift eta alpha δ gamma a x k q H hδ ha hend hc).replies_length hr]
  simpa only [List.length_ofFn] using subdivisionCalls_le d M δ (List.ofFn q)

theorem executeSubdivisionOracle_calls_le (k : ℕ) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    (run score (executeSubdivisionOracle d M k drift eta alpha δ gamma a x q)).2.length ≤ k * M :=
  executeSubdivisionOracle_replies_length_le d M drift eta alpha δ gamma a x k q H hδ ha hend hc
    (run_replies score _)

/-- Zero depth makes no physical calls even outside every supplier time gate.
The literal leaf/coin/fallback output is still computed. -/
theorem executeSubdivisionListOracle_zero_depth_exactCalls
    (qs : List (Seed d 0)) :
    ExactCalls 0 (executeSubdivisionListOracle d 0 drift eta alpha δ gamma a x qs) := by
  induction qs generalizing a x with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
      have hh : ExactCalls 0
          (executeOracle d 0 (fun u y => drift (a + u) y) eta alpha δ (blockGuide d alpha gamma a x) q) := by
        unfold executeOracle
        split_ifs
        · simp only [List.ofFn_zero, skeletonOracle]
          exact (ExactCalls.done _).map _
        · exact ExactCalls.done _
      exact hh.bind _ (fun head => (ih (a + δ) head.2.1).map _)

theorem executeSubdivisionOracle_zero_depth_exactCalls (k : ℕ)
    (q : Fin k → Seed d 0) :
    ExactCalls 0 (executeSubdivisionOracle d 0 k drift eta alpha δ gamma a x q) :=
  executeSubdivisionListOracle_zero_depth_exactCalls d drift eta alpha δ gamma a x (List.ofFn q)


/-- Equal physical intervals of width h/k; no transformed clock is introduced.
The k=0 total branch is the empty program even though real division is total. -/
def equalBlocksProgram (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) : ScoreProgram (Fin d) (SubdivisionResult d) :=
  executeSubdivisionOracle d M k drift eta alpha (h / (k : ℝ)) gamma 0 x q

@[simp] theorem equalBlocksProgram_zero (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin 0 → Seed d M) :
    equalBlocksProgram d M 0 drift eta alpha h gamma x q = .done (x, []) := by
  simp only [equalBlocksProgram, executeSubdivisionOracle_zero]

/-- One block still re-centers the guide, without assuming gamma 0=x. -/
theorem equalBlocksProgram_one (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin 1 → Seed d M) :
    equalBlocksProgram d M 1 drift eta alpha h gamma x q =
      (executeOracle d M (fun u y => drift (0 + u) y)
        eta alpha h (blockGuide d alpha gamma 0 x) (q 0)).map
        (fun head => (head.2.1, [head])) := by
  simp only [equalBlocksProgram, executeSubdivisionOracle, Nat.cast_one, div_one,
    List.ofFn_succ, List.ofFn_zero, executeSubdivisionListOracle,
    ScoreProgram.map, ScoreProgram.bind]

/-- Exact count on every raw-reply path; rejected records are retained. -/
theorem equalBlocksProgram_exactCalls (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) (hk : 0 < k) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (subdivisionCalls d M (h / (k : ℝ)) (List.ofFn q))
      (equalBlocksProgram d M k drift eta alpha h gamma x q) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  apply executeSubdivisionOracle_exactCalls d M drift eta alpha (h / (k : ℝ))
    gamma 0 x k q h (div_nonneg hh hkR.le) le_rfl
  · have heq : (k : ℝ) * (h / (k : ℝ)) = h := by
      exact mul_div_cancel₀ h (ne_of_gt hkR)
    simpa only [zero_add, heq] using (le_refl h)
  · exact hc

theorem equalBlocksProgram_replies_length_le (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) (hk : 0 < k) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (equalBlocksProgram d M k drift eta alpha h gamma x q) out trace) :
    trace.length ≤ k * M := by
  rw [(equalBlocksProgram_exactCalls d M k drift eta alpha h gamma x q hk hh hc).replies_length hr]
  simpa only [List.length_ofFn] using
    subdivisionCalls_le d M (h / (k : ℝ)) (List.ofFn q)

theorem equalBlocksProgram_calls_le (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) (hk : 0 < k) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    (run score (equalBlocksProgram d M k drift eta alpha h gamma x q)).2.length ≤ k * M :=
  equalBlocksProgram_replies_length_le d M k drift eta alpha h gamma x q hk hh hc
    (run_replies score _)

/-- No discarded invalid/rejected local record: exactly k records always remain. -/
theorem equalBlocksProgram_records_length (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) :
    (run score (equalBlocksProgram d M k drift eta alpha h gamma x q)).1.2.length = k :=
  executeSubdivisionOracle_records_length d M drift score eta alpha (h / (k : ℝ))
    gamma 0 x k q



/-- On the original prechecks, every allocated local depth contributes M calls. -/
theorem subdivisionCalls_eq_of_valid (d M : ℕ) (δ : ℝ)
    (qs : List (Seed d M))
    (hv : ∀ q ∈ qs, valid d δ (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) :
    subdivisionCalls d M δ qs = qs.length * M := by
  induction qs with
  | nil => simp only [subdivisionCalls, List.length_nil, Nat.zero_mul]
  | cons q qs ih =>
      have hq := hv q List.mem_cons_self
      have ht := ih (fun r hr => hv r (List.mem_cons_of_mem _ hr))
      simp only [subdivisionCalls, localSeedCalls, ite_eq_left hq, ht,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem equalBlocksProgram_calls_eq_of_valid (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) (hk : 0 < k) (hh : 0 ≤ h)
    (hc : ∀ u ∈ Icc (0 : ℝ) h, ∀ y, ExactCalls 1 (drift u y))
    (hv : ∀ i, valid d (h / (k : ℝ)) (List.ofFn (q i).1) ∧
      gaussianCoinValid (q i).2.2.1) :
    (run score (equalBlocksProgram d M k drift eta alpha h gamma x q)).2.length = k * M := by
  rw [(equalBlocksProgram_exactCalls d M k drift eta alpha h gamma x q hk hh hc).run_length score]
  have hs := subdivisionCalls_eq_of_valid d M (h / (k : ℝ)) (List.ofFn q) (by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hv i)
  simpa only [List.length_ofFn] using hs

/-- Zero depth costs zero without any time-domain or supplier assumptions. -/
theorem equalBlocksProgram_zero_depth_exactCalls (d k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d 0) :
    ExactCalls 0 (equalBlocksProgram d 0 k drift eta alpha h gamma x q) :=
  executeSubdivisionOracle_zero_depth_exactCalls d drift eta alpha (h / (k : ℝ))
    gamma 0 x k q

/-- At zero width, positive local depth is invalid before every supplier call. -/
theorem executeSubdivisionListOracle_zero_width_exactCalls (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (a : ℝ) (x : E d)
    (qs : List (Seed d (M + 1))) :
    ExactCalls 0 (executeSubdivisionListOracle d (M + 1) drift eta alpha 0 gamma a x qs) := by
  induction qs generalizing a x with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
      have hh : ExactCalls 0
          (executeOracle d (M + 1) (fun u y => drift (a + u) y) eta alpha 0
            (blockGuide d alpha gamma a x) q) := by
        rw [executeOracle_zero_horizon]
        exact ExactCalls.done _
      exact hh.bind _ (fun head => (ih (a + 0) head.2.1).map _)

/-- H=0 always costs zero, while still retaining each complete local record. -/
theorem equalBlocksProgram_zero_horizon_exactCalls (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (x : E d)
    (q : Fin k → Seed d M) :
    ExactCalls 0 (equalBlocksProgram d M k drift eta alpha 0 gamma x q) := by
  cases M with
  | zero => exact equalBlocksProgram_zero_depth_exactCalls d k drift eta alpha 0 gamma x q
  | succ M =>
      simpa only [equalBlocksProgram, executeSubdivisionOracle, zero_div] using
        executeSubdivisionListOracle_zero_width_exactCalls d M drift eta alpha gamma 0 x
          (List.ofFn q)


end SqrtDiffusion.Simulation.PhysicalTime

