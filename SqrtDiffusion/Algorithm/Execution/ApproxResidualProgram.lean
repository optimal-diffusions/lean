import SqrtDiffusion.Algorithm.Execution.ApproxPicardSemantics
import SqrtDiffusion.Algorithm.Execution.ApproxParams
import SqrtDiffusion.Predictor.ResidualValidation

/-! # Residual validation of the final candidate

`sec:validation-construction` of the pinned manuscript.  On each interpolation subinterval `I_ι`
the final candidate `Z^P = Z^{[K_Pic]}` (the stored curve) is validated at the `J_val = Nval + 1`
Chebyshev--Lobatto nodes `u_j` of `I_ι` (`Predictor.retainedNode` with `Nval` in place of `N`).
The derivative of the computed representation is read without score evaluation,
`dZ_{ι,j} = e^{u_j - s} m̂_s^cache + (piece derivative of 𝒰 f)`, and one posterior mean estimate
`m̂^est(Z^P(u_j))` (coarse branch, two score evaluations) is computed at each distinct nominal point:
a shared endpoint of two subintervals is evaluated once, and the same estimate is compared with
both one-sided derivatives.  The statistic is `S = max_{ι,j} |dZ_{ι,j} - m̂_{ι,j}|`, accepted at
the critical value `κ ε` with `κ = 1 / (8 C_L log J_val)`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The stored nodal estimates, the one-sided derivatives, and the statistic of the residual
test. -/
structure ApproxResidualRecord (M Nv : ℕ) (ι : Type u) where
  mhat : Fin M → Fin (Nv + 1) → EuclideanSpace ℝ ι
  dZ : Fin M → Fin (Nv + 1) → EuclideanSpace ℝ ι
  statistic : ℝ

variable {N M : ℕ} (hN : 0 < N) {Nv : ℕ} (hNv : 0 < Nv) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  (z m : EuclideanSpace ℝ ι) (stored : ApproxStored N M ι)

/-- The derivative of the computed candidate within the subinterval `I_ι` at `u`: no score
evaluation. -/
def approxCandidateDerivative (i : Fin M) (u : ℝ) : E :=
  Real.exp (u - s) • m +
    match stored with
    | none => 0
    | some d => retainedPieceDeriv hN s mesh d i u

/-- The residual statistic `max_{ι,j} |dZ_{ι,j} - m̂_{ι,j}|`. -/
def approxResidualStatistic (dZ mhat : Fin M → Fin (Nv + 1) → E) : ℝ :=
  ((Finset.univ.sup fun p : Fin M × Fin (Nv + 1) => ‖dZ p.1 p.2 - mhat p.1 p.2‖₊ : NNReal) : ℝ)

/-- The estimate at the nominal point `(u_j, Z^P(u_j))` of a validation node; a shared endpoint is
not evaluated again. -/
def approxValidationSlotProgram (a : ℝ) (g : E × E) (i : Fin M) (j : Fin (Nv + 1)) :
    ScoreProgram ι E :=
  if i.val ≠ 0 ∧ j.val = 0 then .done 0 else
    (approxEstimateProgram .coarse (retainedNode hNv mesh i j) a
      (approxStoredEval hN s mesh z m stored (retainedNode hNv mesh i j)) g.1 g.2).map
      fun r => r.value

/-- Residual validation of the stored candidate: `2 (M Nv + 1)` score evaluations. -/
def approxResidualProgram (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) :
    ScoreProgram ι (ApproxResidualRecord M Nv ι) :=
  (ScoreProgram.sequence M fun i => ScoreProgram.sequence (Nv + 1) fun j =>
      approxValidationSlotProgram hN hNv s mesh z m stored a (g i j) i j).map fun raw =>
    ⟨approxFillShared raw,
      fun i j => approxCandidateDerivative hN s mesh m stored i (retainedNode hNv mesh i j),
      approxResidualStatistic
        (fun i j => approxCandidateDerivative hN s mesh m stored i (retainedNode hNv mesh i j))
        (approxFillShared raw)⟩

theorem approxValidationSlotProgram_exactCalls (a : ℝ) (g : E × E) (i : Fin M)
    (j : Fin (Nv + 1)) :
    ExactCalls (approxSlotCount .coarse i j)
      (approxValidationSlotProgram hN hNv s mesh z m stored a g i j) := by
  unfold approxValidationSlotProgram approxSlotCount
  split_ifs
  · exact ExactCalls.done _
  · exact (approxEstimateProgram_exactCalls _ _ _ _ _ _).map _

theorem approxResidualProgram_exactCalls (hM : 0 < M) (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) :
    ExactCalls (approxBranchCount .coarse * (M * Nv + 1))
      (approxResidualProgram hN hNv s mesh z m stored a g) := by
  have hin (i : Fin M) := approxExactCalls_sequenceSum (ι := ι) (Nv + 1)
    (fun j => approxSlotCount .coarse i j)
    (fun j => approxValidationSlotProgram hN hNv s mesh z m stored a (g i j) i j)
    (fun j => approxValidationSlotProgram_exactCalls hN hNv s mesh z m stored a (g i j) i j)
  have hout := approxExactCalls_sequenceSum (ι := ι) M
    (fun i => ∑ j : Fin (Nv + 1), approxSlotCount .coarse i j)
    (fun i => ScoreProgram.sequence (Nv + 1) fun j =>
      approxValidationSlotProgram hN hNv s mesh z m stored a (g i j) i j) hin
  rw [approxSlotCount_sum .coarse hM] at hout
  exact hout.map _

/-! ### Interpreted validation -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The estimate (not centered) at a validation slot. -/
def approxValidationValue (a : ℝ) (g : E × E) (i : Fin M) (j : Fin (Nv + 1)) : E :=
  (Oracle.runEstimate .coarse (Oracle.normalizedField score) (retainedNode hNv mesh i j) a
    (approxStoredEval hN s mesh z m stored (retainedNode hNv mesh i j)) g.1 g.2).value

def approxValidationEvents (a : ℝ) (g : E × E) (i : Fin M) (j : Fin (Nv + 1)) :
    List (ScoreEvent ι) :=
  if i.val ≠ 0 ∧ j.val = 0 then [] else
    (Oracle.runEstimate .coarse (Oracle.normalizedField score) (retainedNode hNv mesh i j) a
      (approxStoredEval hN s mesh z m stored (retainedNode hNv mesh i j)) g.1 g.2).evaluations.map
      (scoreEvent score)

/-- The nodal estimates of the interpreted validation. -/
def approxValidationEstimates (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) :
    Fin M → Fin (Nv + 1) → E :=
  fun i j => approxValidationValue hN hNv s mesh z m stored score a
    (g (approxOwner i j).1 (approxOwner i j).2) (approxOwner i j).1 (approxOwner i j).2

def approxResidualPotentialRecord (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) :
    ApproxResidualRecord M Nv ι :=
  ⟨approxValidationEstimates hN hNv s mesh z m stored score a g,
    fun i j => approxCandidateDerivative hN s mesh m stored i (retainedNode hNv mesh i j),
    approxResidualStatistic
      (fun i j => approxCandidateDerivative hN s mesh m stored i (retainedNode hNv mesh i j))
      (approxValidationEstimates hN hNv s mesh z m stored score a g)⟩

def approxResidualEvents (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) : List (ScoreEvent ι) :=
  (List.ofFn fun i : Fin M => (List.ofFn fun j : Fin (Nv + 1) =>
    approxValidationEvents hN hNv s mesh z m stored score a (g i j) i j).flatten).flatten

theorem run_approxValidationSlotProgram (a : ℝ) (g : E × E) (i : Fin M) (j : Fin (Nv + 1)) :
    run score (approxValidationSlotProgram hN hNv s mesh z m stored a g i j) =
      (if i.val ≠ 0 ∧ j.val = 0 then 0 else
        approxValidationValue hN hNv s mesh z m stored score a g i j,
       approxValidationEvents hN hNv s mesh z m stored score a g i j) := by
  unfold approxValidationSlotProgram approxValidationEvents approxValidationValue
  split_ifs with h
  · rfl
  · simp only [run_map, run_approxEstimateProgram]

theorem run_approxResidualProgram (a : ℝ) (g : Fin M → Fin (Nv + 1) → E × E) :
    run score (approxResidualProgram hN hNv s mesh z m stored a g) =
      (approxResidualPotentialRecord hN hNv s mesh z m stored score a g,
        approxResidualEvents hN hNv s mesh z m stored score a g) := by
  unfold approxResidualProgram approxResidualEvents
  rw [run_map, run_sequence]
  simp only [run_sequence, run_approxValidationSlotProgram]
  refine Prod.ext ?_ rfl
  dsimp only
  have hraw : approxFillShared (fun i j =>
      if i.val ≠ 0 ∧ j.val = 0 then 0 else
        approxValidationValue hN hNv s mesh z m stored score a (g i j) i j) =
      approxValidationEstimates hN hNv s mesh z m stored score a g := by
    funext i j
    have hu := approxOwner_unshared hNv i j
    simp only [approxFillShared, approxValidationEstimates, hu, ↓reduceIte]
  rw [hraw]
  rfl

theorem approxResidualProgram_run_length (hM : 0 < M) (a : ℝ)
    (g : Fin M → Fin (Nv + 1) → E × E) :
    (run score (approxResidualProgram hN hNv s mesh z m stored a g)).2.length =
      2 * (M * Nv + 1) := by
  have := (approxResidualProgram_exactCalls hN hNv s mesh z m stored hM a g).run_length score
  simpa [approxBranchCount] using this

/-! ### The acceptance rule and the existing residual test -/

/-- `κ = 1 / (8 C_L log J_val)` of the manuscript, `J_val = Nv + 1`. -/
def approxResidualKappa (CL : ℝ) (Nv : ℕ) : ℝ := 1 / (8 * CL * Real.log ((Nv : ℝ) + 1))

/-- Real statistic bound versus entrywise bound. -/
theorem approxResidualStatistic_le_iff (dZ mhat : Fin M → Fin (Nv + 1) → E) {t : ℝ}
    (ht : 0 ≤ t) :
    approxResidualStatistic dZ mhat ≤ t ↔ ∀ i j, ‖dZ i j - mhat i j‖ ≤ t := by
  unfold approxResidualStatistic
  have : ((Finset.univ.sup fun p : Fin M × Fin (Nv + 1) => ‖dZ p.1 p.2 - mhat p.1 p.2‖₊ : NNReal) : ℝ)
      ≤ t ↔ (Finset.univ.sup fun p : Fin M × Fin (Nv + 1) => ‖dZ p.1 p.2 - mhat p.1 p.2‖₊) ≤
        t.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht]
  rw [this, Finset.sup_le_iff]
  constructor
  · intro h i j
    have := h (i, j) (Finset.mem_univ _)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht] at this
    simpa using this
  · intro h p _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht]
    simpa using h p.1 p.2

include hNv in
/-- **The executed acceptance is the existing residual test** `ResidualTestAccepts` with
`κ = 1 / (8 C_L log J_val)`: the statistic is at most `κ ε` exactly when every nodal residual is. -/
theorem approxResidualAccepts_iff (CL ε : ℝ) (hCL : 0 < CL) (hε : 0 ≤ ε)
    (dZ mhat : Fin M → Fin (Nv + 1) → E) :
    approxAccepts (approxResidualStatistic dZ mhat) (approxResidualKappa CL Nv) ε = true ↔
      ResidualTestAccepts CL ε Nv dZ mhat := by
  have hlog : 0 < Real.log ((Nv : ℝ) + 1) :=
    Real.log_pos (by have : (0 : ℝ) < Nv := by exact_mod_cast hNv
                     linarith)
  have hk : approxResidualKappa CL Nv * ε = ε / (8 * CL * Real.log ((Nv : ℝ) + 1)) := by
    unfold approxResidualKappa
    field_simp
  have ht : 0 ≤ approxResidualKappa CL Nv * ε := by
    rw [hk]; positivity
  rw [approxAccepts_iff, approxResidualStatistic_le_iff dZ mhat ht, hk]
  rfl

/-! ### The stored derivative is a genuine one-sided derivative -/

theorem hasDerivWithinAt_approxStoredEval {h : ℝ} (hm : RetainedMeshHyp s h mesh) (i : Fin M)
    {u : ℝ} (hu : u ∈ Set.Icc (mesh i.castSucc) (mesh i.succ)) :
    HasDerivWithinAt (approxStoredEval hN s mesh z m stored)
      (approxCandidateDerivative hN s mesh m stored i u)
      (Set.Icc (mesh i.castSucc) (mesh i.succ)) u := by
  have hE := (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt
    (s := Set.Icc (mesh i.castSucc) (mesh i.succ))
  cases stored with
  | none =>
    have hf : approxStoredEval hN s mesh z m (none : ApproxStored N M ι) =
        directEulerCurve s z m := funext fun u => approxStoredEval_none hN s mesh z m u
    rw [hf]
    simpa [approxCandidateDerivative] using hE
  | some d =>
    have hC := hasDerivWithinAt_retainedCorrection (hN := hN) hm d i hu
    have hf : approxStoredEval hN s mesh z m (some d) = fun u =>
        directEulerCurve s z m u + retainedCorrection hN s mesh d u := rfl
    rw [hf]
    unfold approxCandidateDerivative
    exact hE.add hC

end SqrtDiffusion.Algorithm.Execution
