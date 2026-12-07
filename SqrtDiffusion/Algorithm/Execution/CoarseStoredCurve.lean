import SqrtDiffusion.Predictor.DirectUpdate
import SqrtDiffusion.Algorithm.Execution.ScoreSequence

/-! # Finite stored coarse curves and literal dyadic-panel node order -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

abbrev CoarseArray (J : ℕ) (ι : Type u) := Fin J → Fin J → EuclideanSpace ℝ ι
abbrev CoarseStored (J : ℕ) (ι : Type u) := Option (CoarseArray J ι)

def coarseStoredEval {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (stored : CoarseStored J ι) (u : ℝ) : E :=
  directEulerCurve s z m u + match stored with
    | none => 0
    | some values => directCoarseNodalIntegral hJ s h values u

@[simp] theorem coarseStoredEval_none {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)
    (z m : E) (u : ℝ) : coarseStoredEval hJ s h z m none u = directEulerCurve s z m u := by
  simp [coarseStoredEval]

theorem coarseStoredEval_startup {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (stored : CoarseStored J ι) {u : ℝ}
    (hu : u ≤ s + directCoarseStartup J h) :
    coarseStoredEval hJ s h z m stored u = directEulerCurve s z m u := by
  cases stored with
  | none => exact coarseStoredEval_none _ _ _ _ _ _
  | some v => simp only [coarseStoredEval, directCoarseNodalIntegral_of_le_startup hJ s hh v hu, add_zero]

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)

def coarseNode (i j : Fin J) : ℝ :=
  lobattoNode J hJ (directCoarseEndpoint J s h i.castSucc)
    (directCoarseEndpoint J s h i.succ) j

def coarseNodeQuery (previous : CoarseStored J ι) (i j : Fin J) :
    Oracle.ScoreEvaluation (ι := ι) :=
  ⟨coarseNode hJ s h i j, coarseStoredEval hJ s h z m previous (coarseNode hJ s h i j)⟩

/-- Every node reads the same old array; shared endpoints still issue separate calls. -/
def coarseRoundProgram (previous : CoarseStored J ι) : ScoreProgram ι (CoarseArray J ι) :=
  sequence J fun i => sequence J fun j =>
    (normalizedAsk (coarseNodeQuery hJ s h z m previous i j)).map
      (fun value => value - Real.exp (coarseNode hJ s h i j - s) • m)

def coarseIterationsProgram : ℕ → ScoreProgram ι (CoarseStored J ι)
  | 0 => .done none
  | K + 1 => (coarseIterationsProgram K).bind fun previous =>
      (coarseRoundProgram hJ s h z m previous).map some

theorem coarseRoundProgram_exactCalls (previous : CoarseStored J ι) :
    ExactCalls (J ^ 2) (coarseRoundProgram hJ s h z m previous) := by
  have hi (i : Fin J) := exactCalls_sequence J 1
    (fun j => (normalizedAsk (coarseNodeQuery hJ s h z m previous i j)).map
      (fun value => value - Real.exp (coarseNode hJ s h i j - s) • m))
    (fun _ => (normalizedAsk_exactCalls _).map _)
  simpa only [coarseRoundProgram, Nat.mul_one, pow_two] using
    exactCalls_sequence J (J * 1) _ hi

theorem coarseIterationsProgram_exactCalls (K : ℕ) :
    ExactCalls (K * J ^ 2) (coarseIterationsProgram hJ s h z m K) := by
  induction K with
  | zero => simpa [coarseIterationsProgram] using (ExactCalls.done (none : CoarseStored J ι))
  | succ K ih =>
    simpa [coarseIterationsProgram, Nat.add_mul] using
      ih.bind _ (fun previous => (coarseRoundProgram_exactCalls hJ s h z m previous).map some)

end SqrtDiffusion.Algorithm.Execution
