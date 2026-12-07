import SqrtDiffusion.Simulation.NestedOneCoinSubdivisionOracle

/-! # Actual CorrectorV3 one-coin subdivision

The original retarded guide data stay fixed. Only the local drift clock is
translated by the interval start. At offset zero the local adapter is exactly
the existing `correctorExecute`; subsequent intervals continue from the actual
returned endpoint, including fallback. The source equal partition has positive
`k`, length `H/k`, and total transformed time at most `correctorClock eta h`.

These are deterministic exact-real oracle semantics and physical instruction
counts. No probability product, kernel, error composition, or scalar budget
choice is supplied here.
-/
noncomputable section
open Set
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-- Time-translated local execution, retaining the original corrector data. -/
def shiftedCorrectorExecute (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (a δ : ℝ) (x : E d)
    (q : Seed d M) : ScoreProgram (Fin d) (Bool × Record d) :=
  executeOracle d M
    (fun u y => CorrectorV3.driftProgram hJ s h eta R z mean stored (a + u) y)
    eta δ x q

theorem shiftedCorrectorExecute_zero (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ : ℝ) (x : E d) (q : Seed d M) :
    shiftedCorrectorExecute d M hJ s h eta R z mean stored 0 δ x q =
      correctorExecute d M hJ s h eta R z mean stored δ x q := by
  simp only [shiftedCorrectorExecute, zero_add, correctorExecute]

theorem run_shiftedCorrectorExecute (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (a δ : ℝ) (x : E d) (q : Seed d M) (score : ℝ → E d → E d) :
    (run score (shiftedCorrectorExecute d M hJ s h eta R z mean stored a δ x q)).1 =
      execute d M (fun u y => (run score
        (CorrectorV3.driftProgram hJ s h eta R z mean stored (a + u) y)).1)
        eta δ x q :=
  run_executeOracle ..

/-- The original corrector supplier makes exactly one physical call throughout
the supplied absolute transformed-clock domain. -/
theorem correctorDrift_exactCalls_on (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (H : ℝ) (hH : H ≤ correctorClock eta h) :
    ∀ u ∈ Icc (0 : ℝ) H, ∀ y,
      ExactCalls 1 (CorrectorV3.driftProgram hJ s h eta R z mean stored u y) := by
  intro u hu y
  have hg : u ∈ Icc (0 : ℝ) (correctorClock eta h) := ⟨hu.1, hu.2.trans hH⟩
  simpa only [ite_eq_left hg] using
    CorrectorV3.driftProgram_exactCalls hJ s h eta R z mean stored u y

def correctorSubdivisionOracle (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin k → Seed d M) :
    ScoreProgram (Fin d) (SubdivisionResult d) :=
  executeSubdivisionOracle d M k
    (CorrectorV3.driftProgram hJ s h eta R z mean stored) eta δ a x q

/-- Each chronological step is precisely the shifted local adapter. -/
theorem correctorSubdivisionOracle_cons (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin (k + 1) → Seed d M) :
    correctorSubdivisionOracle d M (k + 1) hJ s h eta R z mean stored δ a x q =
      (shiftedCorrectorExecute d M hJ s h eta R z mean stored a δ x (q 0)).bind
        (fun head =>
          (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ (a + δ)
            head.2.1 (fun i => q i.succ)).map (fun tail => (tail.1, head :: tail.2))) := by
  simp only [correctorSubdivisionOracle, executeSubdivisionOracle, List.ofFn_succ,
    executeSubdivisionListOracle, shiftedCorrectorExecute]

/-- The first interval at clock zero uses the inherited `correctorExecute`. -/
theorem correctorSubdivisionOracle_first (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ : ℝ) (x : E d) (q : Fin (k + 1) → Seed d M) :
    correctorSubdivisionOracle d M (k + 1) hJ s h eta R z mean stored δ 0 x q =
      (correctorExecute d M hJ s h eta R z mean stored δ x (q 0)).bind (fun head =>
        (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ δ head.2.1
          (fun i => q i.succ)).map (fun tail => (tail.1, head :: tail.2))) := by
  rw [correctorSubdivisionOracle_cons, shiftedCorrectorExecute_zero, zero_add]

/-- Full interpreter identity retains all chronological local records and
all raw physical answers; local record site times remain local. -/
theorem run_correctorSubdivisionOracle (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin k → Seed d M) (score : ℝ → E d → E d) :
    run score (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ a x q) =
      (subdivision d M (fun u y => (run score
        (CorrectorV3.driftProgram hJ s h eta R z mean stored u y)).1)
        eta δ a x (List.ofFn q),
       subdivisionTrace d M (CorrectorV3.driftProgram hJ s h eta R z mean stored)
        score eta δ a x (List.ofFn q)) := by
  exact run_executeSubdivisionOracle ..

theorem correctorSubdivisionOracle_exactCalls (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hH : H ≤ correctorClock eta h) :
    ExactCalls (subdivisionCalls d M δ (List.ofFn q))
      (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ a x q) := by
  apply executeSubdivisionOracle_exactCalls d M _ eta δ a x k q H hδ ha hend
  exact correctorDrift_exactCalls_on d hJ s h eta R z mean stored H hH

/-- Every finite selected raw-answer execution obeys the physical-query bound. -/
theorem correctorSubdivisionOracle_replies_length_le (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hH : H ≤ correctorClock eta h) {out : SubdivisionResult d}
    {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ a x q)
      out trace) : trace.length ≤ k * M := by
  rw [(correctorSubdivisionOracle_exactCalls d M k hJ s h eta R z mean stored
    δ a x q H hδ ha hend hH).replies_length hr]
  simpa only [List.length_ofFn] using subdivisionCalls_le d M δ (List.ofFn q)

theorem correctorSubdivisionOracle_calls_le (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (δ a : ℝ) (x : E d) (q : Fin k → Seed d M)
    (H : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hend : a + (k : ℝ) * δ ≤ H)
    (hH : H ≤ correctorClock eta h) (score : ℝ → E d → E d) :
    (run score (correctorSubdivisionOracle d M k hJ s h eta R z mean stored δ a x q)).2.length
      ≤ k * M :=
  correctorSubdivisionOracle_replies_length_le d M k hJ s h eta R z mean stored
    δ a x q H hδ ha hend hH (run_replies score _)

/-- Literal equal partition. Its source-facing count theorem keeps `0 < k`
explicit; the zero-step program is separately meaningful. -/
def correctorEqualSubdivision (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (H : ℝ) (x : E d) (q : Fin k → Seed d M) :
    ScoreProgram (Fin d) (SubdivisionResult d) :=
  correctorSubdivisionOracle d M k hJ s h eta R z mean stored (H / (k : ℝ)) 0 x q

theorem equalPartition_clock (k : ℕ) (hk : 0 < k) (H : ℝ) :
    (k : ℝ) * (H / (k : ℝ)) = H := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp

theorem correctorEqualSubdivision_exactCalls (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (H : ℝ) (x : E d) (q : Fin k → Seed d M) (hk : 0 < k)
    (hH0 : 0 ≤ H) (hH : H ≤ correctorClock eta h) :
    ExactCalls (subdivisionCalls d M (H / (k : ℝ)) (List.ofFn q))
      (correctorEqualSubdivision d M k hJ s h eta R z mean stored H x q) := by
  apply correctorSubdivisionOracle_exactCalls d M k hJ s h eta R z mean stored
    (H / (k : ℝ)) 0 x q H (div_nonneg hH0 (Nat.cast_nonneg _)) le_rfl
    (by rw [zero_add, equalPartition_clock k hk H]) hH

theorem correctorEqualSubdivision_replies_length_le (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (H : ℝ) (x : E d) (q : Fin k → Seed d M) (hk : 0 < k)
    (hH0 : 0 ≤ H) (hH : H ≤ correctorClock eta h)
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (correctorEqualSubdivision d M k hJ s h eta R z mean stored H x q)
      out trace) : trace.length ≤ k * M := by
  rw [(correctorEqualSubdivision_exactCalls d M k hJ s h eta R z mean stored
    H x q hk hH0 hH).replies_length hr]
  simpa only [List.length_ofFn] using subdivisionCalls_le d M (H / (k : ℝ)) (List.ofFn q)

theorem correctorEqualSubdivision_calls_le (d M k : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (H : ℝ) (x : E d) (q : Fin k → Seed d M) (hk : 0 < k)
    (hH0 : 0 ≤ H) (hH : H ≤ correctorClock eta h) (score : ℝ → E d → E d) :
    (run score (correctorEqualSubdivision d M k hJ s h eta R z mean stored H x q)).2.length
      ≤ k * M :=
  correctorEqualSubdivision_replies_length_le d M k hJ s h eta R z mean stored
    H x q hk hH0 hH (run_replies score _)

end SqrtDiffusion.Simulation.OneCoin
