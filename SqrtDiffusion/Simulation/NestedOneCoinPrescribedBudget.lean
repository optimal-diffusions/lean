import SqrtDiffusion.Simulation.NestedOneCoinBudget
import SqrtDiffusion.Simulation.NestedOneCoinCorrectorSubdivision

/-!
# Physical query bounds for the prescribed one-coin subdivision

The existing literal program is instantiated with the source subdivision count,
ceiling depth and equal interval width. Bounds hold for every finite raw-reply
execution, including invalid seeds and rejected proposals. The source moment
order is used in the program and its dependent seed type.

The combined receipt also retains the existing local numerical gates and scalar
accumulated-error expression. That scalar expression is not a sampler-law error
claim. No drift-norm bound is inferred from the scheduling parameter `β`.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram

abbrev PrescribedSeeds (d : ℕ) (C β eta H p : ℝ) :=
  Fin (subdivisionCount C β eta H p) → Seed d (truncationDepth C p)

/-- The literal subdivision program at the prescribed scalar choices. -/
def prescribedSubdivisionOracle (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (C β eta H p : ℝ) (x : E d) (q : PrescribedSeeds d C β eta H p) :
    ScoreProgram (Fin d) (SubdivisionResult d) :=
  executeSubdivisionOracle d (truncationDepth C p) (subdivisionCount C β eta H p)
    drift eta (H / (subdivisionCount C β eta H p : ℝ)) 0 x q

theorem subdivisionCount_pos (C β eta H p : ℝ) : 0 < subdivisionCount C β eta H p :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_driftSubdivisionCount _ _ _ _)

@[simp] theorem subdivisionCount_zero_beta (C eta H p : ℝ) :
    subdivisionCount C 0 eta H p = 1 := by
  simp only [subdivisionCount, zero_div, driftSubdivisionCount_zero_beta]

@[simp] theorem subdivisionCount_zero_horizon (C β eta p : ℝ) :
    subdivisionCount C β eta 0 p = 1 := by
  simp [subdivisionCount, driftSubdivisionCount]

/-- Reuse the source logarithmic moment supplier in its original normalized clock. -/
theorem sourceMomentOrder_ge_two (C β eta H ε : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4) :
    2 ≤ sourceMomentOrder C β eta H ε :=
  driftSourceMomentOrder_ge_two (β := β / eta) hC (mul_pos heta hH) hε hεhi

/-- Complete local records are retained, regardless of acceptance outcomes. -/
theorem prescribedSubdivision_records_length (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (C β eta H p : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H p) :
    (run score (prescribedSubdivisionOracle d drift C β eta H p x q)).1.2.length =
      subdivisionCount C β eta H p :=
  executeSubdivisionOracle_records_length d (truncationDepth C p) drift score eta
    (H / (subdivisionCount C β eta H p : ℝ)) 0 x (subdivisionCount C β eta H p) q

/-- Cast the actual every-reply physical count into the prescribed polynomial bound. -/
theorem prescribedSubdivision_replies_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (C β eta H p : ℝ) (x : E d) (q : PrescribedSeeds d C β eta H p)
    (hC : 128 ≤ C) (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (prescribedSubdivisionOracle d drift C β eta H p x q) out trace) :
    (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 := by
  have hk := subdivisionCount_pos C β eta H p
  have hw : 0 ≤ H / (subdivisionCount C β eta H p : ℝ) :=
    (div_pos hH (Nat.cast_pos.mpr hk)).le
  have hclock : 0 + (subdivisionCount C β eta H p : ℝ) *
      (H / (subdivisionCount C β eta H p : ℝ)) ≤ H := by
    rw [zero_add, equalPartition_clock _ hk H]
  have hcount := executeSubdivisionOracle_replies_length_le d (truncationDepth C p)
    drift eta (H / (subdivisionCount C β eta H p : ℝ)) 0 x
    (subdivisionCount C β eta H p) q H hw le_rfl hclock hc hr
  have hreal : (trace.length : ℝ) ≤
      (subdivisionCount C β eta H p : ℝ) * (truncationDepth C p : ℝ) := by
    exact_mod_cast hcount
  exact hreal.trans (subdivision_depth_product_bound C β eta H p hC heta hH hp)

theorem prescribedSubdivision_calls_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (C β eta H p : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H p)
    (hC : 128 ≤ C) (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    ((run score (prescribedSubdivisionOracle d drift C β eta H p x q)).2.length : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 :=
  prescribedSubdivision_replies_bound d drift C β eta H p x q hC heta hH hp hc
    (run_replies score _)

/-- The source moment order appears in both the typed seed and executed program. -/
theorem source_prescribed_replies_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (C β eta H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (prescribedSubdivisionOracle d drift C β eta H
      (sourceMomentOrder C β eta H ε) x q) out trace) :
    let p := sourceMomentOrder C β eta H ε
    (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 := by
  have hC128 : 128 ≤ C := by linarith
  exact prescribedSubdivision_replies_bound d drift C β eta H _ x q hC128 heta hH
    (sourceMomentOrder_ge_two C β eta H ε hC128 heta hH hε hεhi) hc hr

/-- Operational physical query bound and the inherited scalar numerical receipt.
The last clause is an arithmetic error expression, not an output-law assertion. -/
theorem source_prescribed_budget (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (C β eta H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (prescribedSubdivisionOracle d drift C β eta H
      (sourceMomentOrder C β eta H ε) x q) out trace) :
    let p := sourceMomentOrder C β eta H ε
    let k := subdivisionCount C β eta H p
    let m := truncationDepth C p
    let δ := H / (k : ℝ)
    2 ≤ p ∧ 0 < δ ∧ β ^ 2 * δ / eta * p ≤ 1/50 ∧
      (β / eta) ^ 2 * (eta * δ) * 2 ≤ 1/128 ∧
      (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 ∧
      (k : ℝ) * (8 * ((1/2 : ℝ) ^ m) ^ 2 + 8 * (2 : ℝ) ^ (-p-2)) ≤ ε ^ 2 := by
  have hC128 : 128 ≤ C := by linarith
  have hp := sourceMomentOrder_ge_two C β eta H ε hC128 heta hH hε hεhi
  have hg := subdivision_local_gates C β eta H _ hC128 heta hH hp
  exact ⟨hp, hg.1, hg.2.1, hg.2.2,
    source_prescribed_replies_bound d drift C β eta H ε x q hC heta hH hε hεhi hc hr,
    source_accumulated_error C β eta H ε hC heta hH hε hεhi⟩

theorem source_prescribed_calls_bound (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (C β eta H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4)
    (hc : ∀ u ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift u y)) :
    let p := sourceMomentOrder C β eta H ε
    ((run score (prescribedSubdivisionOracle d drift C β eta H p x q)).2.length : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 :=
  source_prescribed_replies_bound d drift C β eta H ε x q hC heta hH hε hεhi hc
    (run_replies score _)

/-- Actual retarded corrector; the original guide data remain fixed. -/
def correctorPrescribedSubdivision (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (C β H p : ℝ) (x : E d) (q : PrescribedSeeds d C β eta H p) :
    ScoreProgram (Fin d) (SubdivisionResult d) :=
  prescribedSubdivisionOracle d (CorrectorV3.driftProgram hJ s h eta R z mean stored)
    C β eta H p x q

theorem correctorPrescribedSubdivision_eq (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (C β H p : ℝ) (x : E d) (q : PrescribedSeeds d C β eta H p) :
    correctorPrescribedSubdivision d hJ s h eta R z mean stored C β H p x q =
      correctorEqualSubdivision d (truncationDepth C p) (subdivisionCount C β eta H p)
        hJ s h eta R z mean stored H x q := rfl

theorem source_correctorPrescribed_replies_bound (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (C β H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4) (hclock : H ≤ correctorClock eta h)
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (correctorPrescribedSubdivision d hJ s h eta R z mean stored C β H
      (sourceMomentOrder C β eta H ε) x q) out trace) :
    let p := sourceMomentOrder C β eta H ε
    (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 :=
  source_prescribed_replies_bound d (CorrectorV3.driftProgram hJ s h eta R z mean stored)
    C β eta H ε x q hC heta hH hε hεhi
    (correctorDrift_exactCalls_on d hJ s h eta R z mean stored H hclock) hr

theorem source_correctorPrescribed_budget (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (C β H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4) (hclock : H ≤ correctorClock eta h)
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (correctorPrescribedSubdivision d hJ s h eta R z mean stored C β H
      (sourceMomentOrder C β eta H ε) x q) out trace) :
    let p := sourceMomentOrder C β eta H ε
    let k := subdivisionCount C β eta H p
    let m := truncationDepth C p
    let δ := H / (k : ℝ)
    2 ≤ p ∧ 0 < δ ∧ β ^ 2 * δ / eta * p ≤ 1/50 ∧
      (β / eta) ^ 2 * (eta * δ) * 2 ≤ 1/128 ∧
      (trace.length : ℝ) ≤ (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 ∧
      (k : ℝ) * (8 * ((1/2 : ℝ) ^ m) ^ 2 + 8 * (2 : ℝ) ^ (-p-2)) ≤ ε ^ 2 :=
  source_prescribed_budget d (CorrectorV3.driftProgram hJ s h eta R z mean stored)
    C β eta H ε x q hC heta hH hε hεhi
    (correctorDrift_exactCalls_on d hJ s h eta R z mean stored H hclock) hr

theorem source_correctorPrescribed_calls_bound (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R : ℝ) (z mean : E d) (stored : CorrectorStored J (Fin d))
    (score : ℝ → E d → E d) (C β H ε : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta H (sourceMomentOrder C β eta H ε))
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H)
    (hε : 0 < ε) (hεhi : ε < 1/4) (hclock : H ≤ correctorClock eta h) :
    let p := sourceMomentOrder C β eta H ε
    ((run score (correctorPrescribedSubdivision d hJ s h eta R z mean stored
      C β H p x q)).2.length : ℝ) ≤
      (C + 1) * p + C * (C + 1) * (β ^ 2 * H / eta) * p ^ 2 :=
  source_correctorPrescribed_replies_bound d hJ s h eta R z mean stored
    C β H ε x q hC heta hH hε hεhi hclock (run_replies score _)

private theorem executeOracle_zero_horizon_exactCalls (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta : ℝ) (x : E d)
    (q : Seed d M) : ExactCalls 0 (executeOracle d M drift eta 0 x q) := by
  classical
  cases M with
  | zero =>
      unfold executeOracle
      split_ifs
      · simp only [List.ofFn_zero, skeletonOracle]
        exact (ExactCalls.done _).map _
      · exact ExactCalls.done _
  | succ M =>
      have hv : ¬ (valid d 0 (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) := by
        simp [List.ofFn_succ, valid]
      simp only [executeOracle, ite_eq_right hv]
      exact ExactCalls.done _

private theorem executeSubdivisionListOracle_zero_width_exactCalls (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (eta a : ℝ) (x : E d)
    (qs : List (Seed d M)) :
    ExactCalls 0 (executeSubdivisionListOracle d M drift eta 0 a x qs) := by
  induction qs generalizing a x with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
      exact (executeOracle_zero_horizon_exactCalls d M
        (fun u y => drift (a + u) y) eta x q).bind _
        (fun head => (ih (a + 0) head.2.1).map _)

/-- A separate total-program zero-horizon fact, without scalar or supplier gates.
The source count still retains one local record; no positive-width claim is made. -/
theorem prescribedSubdivision_zero_horizon_exactCalls (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d)) (C β eta p : ℝ) (x : E d)
    (q : PrescribedSeeds d C β eta 0 p) :
    ExactCalls 0 (prescribedSubdivisionOracle d drift C β eta 0 p x q) := by
  simpa only [prescribedSubdivisionOracle, executeSubdivisionOracle, zero_div] using
    executeSubdivisionListOracle_zero_width_exactCalls d (truncationDepth C p)
      drift eta 0 x (List.ofFn q)

end SqrtDiffusion.Simulation.OneCoin
