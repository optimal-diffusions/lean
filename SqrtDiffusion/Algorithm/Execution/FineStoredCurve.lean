import SqrtDiffusion.Predictor.DirectUpdate
import SqrtDiffusion.Algorithm.Execution.ScoreSequence

/-! # Finite stored fine curves

Only the Euler tag or the final round's finite vector is stored. Evaluation
uses the existing finite polynomial primitive and has no field/oracle input.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

abbrev FineStored (J : ℕ) (ι : Type u) := Option (Fin J → EuclideanSpace ℝ ι)

def fineStoredEval {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (stored : FineStored J ι) (u : ℝ) : E :=
  directEulerCurve s z m u +
    match stored with
    | none => 0
    | some values => directFineNodalIntegral hJ s h values u

@[simp] theorem fineStoredEval_none {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (u : ℝ) :
    fineStoredEval hJ s h z m none u = directEulerCurve s z m u := by
  simp [fineStoredEval]

@[simp] theorem fineStoredEval_self {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (stored : FineStored J ι) : fineStoredEval hJ s h z m stored s = z := by
  cases stored <;> simp [fineStoredEval]

/-- Increasing indices 1,...,J-1, excluding only the cached starting node. -/
def fineFreshIndex {J : ℕ} (hJ : 2 ≤ J) (j : Fin (J - 1)) : Fin J :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

@[simp] theorem fineFreshIndex_val {J : ℕ} (hJ : 2 ≤ J) (j : Fin (J - 1)) :
    (fineFreshIndex hJ j).val = j.val + 1 := rfl

/-- The zeroth centered sample is zero by cached reuse, not an oracle call. -/
def fillFineNodes {J : ℕ} (v : Fin (J - 1) → E) (j : Fin J) : E :=
  if hj : j.val = 0 then 0 else v ⟨j.val - 1, by have := j.isLt; omega⟩

omit [Fintype ι] in
@[simp] theorem fillFineNodes_zero {J : ℕ} (hJ : 2 ≤ J) (v : Fin (J - 1) → E) :
    fillFineNodes v ⟨0, by omega⟩ = 0 := by simp [fillFineNodes]

omit [Fintype ι] in
@[simp] theorem fillFineNodes_fresh {J : ℕ} (hJ : 2 ≤ J)
    (v : Fin (J - 1) → E) (j : Fin (J - 1)) :
    fillFineNodes v (fineFreshIndex hJ j) = v j := by simp [fillFineNodes, fineFreshIndex]

omit [Fintype ι] in
/-- Filling the cached zero and all genuinely fresh samples reconstructs the full nodal vector. -/
theorem fillFineNodes_eq {J : ℕ} (hJ : 2 ≤ J) (v : Fin J → E)
    (hz : v ⟨0, by omega⟩ = 0) :
    fillFineNodes (fun j => v (fineFreshIndex hJ j)) = v := by
  funext j
  by_cases hj : j.val = 0
  · have he : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [he]
    simp [fillFineNodes, hz]
  · simp only [fillFineNodes, dite_eq_right hj]
    congr 1
    apply Fin.ext
    simp only [fineFreshIndex_val]
    omega

end SqrtDiffusion.Algorithm.Execution
