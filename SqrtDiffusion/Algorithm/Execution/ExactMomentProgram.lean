import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution
import SqrtDiffusion.Tests.ExactMomentRun

/-! # Literal physical instructions for the existing exact moment test -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
open scoped RealInnerProductSpace
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Pure finite assembly from returned normalized values; there is no score argument. -/
def assembleMoment (u v : ℝ) (x cache nominal : E) (δ : ℝ) (N : ℕ)
    (gs values : Fin N → E) : Tests.ExactMomentRun (ι := ι) N :=
  let ε := Tests.exactProbeCommonStep u x δ N gs
  let ζ := v⁻¹ • nominal - cache
  let H : Fin N → E := fun i => (v⁻¹) ^ 2 • (ε⁻¹ • (values i - nominal)) +
    ⟪ζ, gs i⟫ • ζ
  ⟨ε, nominal, ζ, H, Real.sqrt ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2),
    (N : ℝ)⁻¹ * ∑ i, ⟪gs i, H i⟫,
    List.ofFn (fun i : Fin N => ⟨u, x + ε • gs i⟩)⟩

def momentProbeQuery (u : ℝ) (x : E) (δ : ℝ) (N : ℕ)
    (gs : Fin N → E) (i : Fin N) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨u, x + Tests.exactProbeCommonStep u x δ N gs • gs i⟩

/-- The nominal and starting cache are reused, with exactly N physical calls. -/
def cachedMomentProgram (u v : ℝ) (x cache nominal : E) (δ : ℝ) (N : ℕ)
    (gs : Fin N → E) : ScoreProgram ι (Tests.ExactMomentRun (ι := ι) N) :=
  (sequence N (fun i => normalizedAsk (momentProbeQuery u x δ N gs i))).map
    (assembleMoment u v x cache nominal δ N gs)

/-- The first actual nominal answer is passed directly to the cached program. -/
def momentProgram (u v : ℝ) (x cache : E) (δ : ℝ) (N : ℕ)
    (gs : Fin N → E) : ScoreProgram ι (Tests.ExactMomentRun (ι := ι) N) :=
  (normalizedAsk ⟨u, x⟩).bind fun nominal =>
    (cachedMomentProgram u v x cache nominal δ N gs).map fun r =>
      { r with evaluations := ⟨u, x⟩ :: r.evaluations }

theorem cachedMomentProgram_exactCalls (u v : ℝ) (x cache nominal : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    ExactCalls N (cachedMomentProgram u v x cache nominal δ N gs) := by
  simpa only [Nat.mul_one, cachedMomentProgram] using
    (exactCalls_sequence N 1 _ (fun i => normalizedAsk_exactCalls _)).map
      (assembleMoment u v x cache nominal δ N gs)

theorem momentProgram_exactCalls (u v : ℝ) (x cache : E) (δ : ℝ) (N : ℕ)
    (gs : Fin N → E) : ExactCalls (N + 1) (momentProgram u v x cache δ N gs) := by
  simpa only [Nat.add_comm, momentProgram] using
    (normalizedAsk_exactCalls (⟨u, x⟩ : Oracle.ScoreEvaluation)).bind _
      (fun nominal => (cachedMomentProgram_exactCalls u v x cache nominal δ N gs).map _)

/-- This is the actual ordered physical event, including the unnormalized answer. -/
def scoreEvent (score : ℝ → E → E) (q : Oracle.ScoreEvaluation (ι := ι)) : ScoreEvent ι :=
  (q, score q.variance q.physicalPoint)

def momentProbeEvents (score : ℝ → E → E) (u : ℝ) (x : E) (δ : ℝ) (N : ℕ)
    (gs : Fin N → E) : List (ScoreEvent ι) :=
  List.ofFn (fun i => scoreEvent score (momentProbeQuery u x δ N gs i))

theorem run_cachedMomentProgram (score : ℝ → E → E) (u v : ℝ)
    (x cache nominal : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    run score (cachedMomentProgram u v x cache nominal δ N gs) =
      (Tests.runExactMomentCached (Oracle.normalizedField score) u v x cache nominal δ N gs,
        momentProbeEvents score u x δ N gs) := by
  rw [cachedMomentProgram, run_map, run_sequence]
  simp only [run_normalizedAsk]
  apply Prod.ext
  · rfl
  · simp [momentProbeEvents, scoreEvent, List.ofFn_eq_map, ← List.flatMap_def, ← List.map_eq_flatMap]

theorem run_momentProgram (score : ℝ → E → E) (u v : ℝ)
    (x cache : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    run score (momentProgram u v x cache δ N gs) =
      (Tests.runExactMoment (Oracle.normalizedField score) u v x cache δ N gs,
        scoreEvent score ⟨u, x⟩ :: momentProbeEvents score u x δ N gs) := by
  rw [momentProgram, run_bind, run_normalizedAsk]
  simp only [run_map, run_cachedMomentProgram]
  rfl

theorem cachedMoment_evaluations_eq_trace (score : ℝ → E → E) (u v : ℝ)
    (x cache nominal : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (run score (cachedMomentProgram u v x cache nominal δ N gs)).1.evaluations =
      (run score (cachedMomentProgram u v x cache nominal δ N gs)).2.map Prod.fst := by
  rw [run_cachedMomentProgram]
  simp [Tests.runExactMomentCached, momentProbeEvents, scoreEvent, momentProbeQuery, Function.comp_def]

theorem moment_evaluations_eq_trace (score : ℝ → E → E) (u v : ℝ)
    (x cache : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (run score (momentProgram u v x cache δ N gs)).1.evaluations =
      (run score (momentProgram u v x cache δ N gs)).2.map Prod.fst := by
  rw [run_momentProgram]
  simp [Tests.runExactMoment, Tests.runExactMomentCached, momentProbeEvents, scoreEvent, momentProbeQuery, Function.comp_def]

end SqrtDiffusion.Algorithm.Execution
