import SqrtDiffusion.Algorithm.V3SamplerInv
import SqrtDiffusion.Algorithm.V3SamplerInst
import SqrtDiffusion.Complexity.V3Count.Main

/-! # The recorded run of the comparison process

`docs/implementation/V3-sampler.md`.  Along the comparison process the recorded history `x : RecHist S n` is a chain of
records (`ae_isChain`), `n = nMax S`.  This module defines the events and readouts used by Claims B, C, D:

* `ExcSet`, `RejSet`, `ExhSet`: the first exception occurred, a coarse step of length at most `2 h_f` was rejected, the
  budget was exhausted;
* `ReadyAt c i y`: the round `i` is the predictor and tests round that *executes* the interval `c` (the budget rule
  passed), `ReadyAt` is the event `ρ^c_i` of `AdaptiveChain.restricted_start`;
* `runOf x`: the executed steps of the history before the first exception, as a `V3Run` (`V3Count`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData}

/-- The number of rounds: enough for the loop to end on every execution (`IsChain.phase_end`). -/
def nMax (S : DirApproxSchedData) : ℕ := 2 * (Item.potential S).card + 4

/-- The record of coordinate `i` of a history (`default` beyond the last coordinate). -/
def rr {n : ℕ} (x : RecHist S n) (i : ℕ) : Rec S :=
  if h : i ≤ n then x ⟨i, mem_Iic.2 h⟩ else default

theorem lastRec_restrict {n i : ℕ} (hi : i ≤ n) (x : RecHist S n) :
    lastRec i (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi x) = rr x i := by
  simp [lastRec, rr, hi, frestrictLe₂]

theorem rr_succ {n i : ℕ} (hi : i < n) (x : RecHist S n) : x ⟨i + 1, mem_Iic.2 hi⟩ = rr x (i + 1) := by
  simp [rr, Nat.succ_le_of_lt hi]

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

/-- The law of the recorded history of the comparison process. -/
def compLaw : Measure (RecHist S (nMax S)) :=
  finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) (nMax S)

instance : IsProbabilityMeasure (compLaw prior score N tf Kc) := by
  unfold compLaw; infer_instance

/-- **The recorded history of the comparison process is a chain, almost surely.** -/
theorem ae_isChain : ∀ᵐ x ∂(compLaw prior score N tf Kc), IsChain prior score N (nMax S) (rr x) := by
  filter_upwards [ae_chain_RelP prior score N tf Kc (nMax S)] with x hx
  have hn : 1 < nMax S := by unfold nMax; omega
  refine ⟨?_, ?_⟩
  · have h0 := hx 0 (by omega)
    simp only [RelP, ite_true] at h0
    rw [rr_succ (x := x) (by omega : 0 < nMax S)] at h0
    exact h0
  · intro i h1 hi
    have h0 := hx i hi
    have hi0 : i ≠ 0 := by omega
    simp only [RelP, hi0, ite_false] at h0
    rw [lastRec_restrict hi.le, rr_succ (x := x) hi] at h0
    exact h0

/-- **The loop has ended at the last round**, almost surely: the visited time is `u_max`. -/
theorem final_time_ae : ∀ᵐ x ∂(compLaw prior score N tf Kc), (lastRec (nMax S) x).time = (Gr S).uMax := by
  filter_upwards [ae_isChain prior score N tf Kc] with x hx
  have h4 : (rr x (nMax S)).phase = 4 := hx.phase_end (by unfold nMax; omega) le_rfl
  have : lastRec (nMax S) x = rr x (nMax S) := by
    have h := lastRec_restrict (le_refl (nMax S)) x
    rwa [frestrictLe₂_self'] at h
  rw [this]
  exact Rec.time_phase4 _ h4

/-- **The comparison process as an adaptive exact-transition chain** with `nMax S` rounds. -/
def compChainN : AdaptiveChain (X := fun _ : ℕ => Rec S) (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax
    (nMax S) (mu0 S) (kap S prior score N tf Kc true) :=
  compChain prior score N tf Kc (nMax S) (final_time_ae prior score N tf Kc)

/-- The first exception occurred. -/
def ExcSet (n : ℕ) : Set (RecHist S n) := {x | ∃ i, ∃ h : i ≤ n, (x ⟨i, mem_Iic.2 h⟩).exc = true}

/-- A coarse step of length at most `2 h_f` was rejected. -/
def RejSet (n : ℕ) : Set (RecHist S n) := {x | ∃ i, ∃ h : i ≤ n, (x ⟨i, mem_Iic.2 h⟩).halt = 2}

/-- The budget was exhausted. -/
def ExhSet (n : ℕ) : Set (RecHist S n) := {x | ∃ i, ∃ h : i ≤ n, (x ⟨i, mem_Iic.2 h⟩).halt = 1}

/-- The round `i` (as a function of the history through coordinate `i`) is the predictor and tests round that executes the
interval `c`: the budget rule passes and `c` is a potential interval. -/
def ReadyAt (c : Item) (i : ℕ) (y : RecHist S i) : Prop :=
  1 ≤ i ∧ (lastRec i y).phase = 1 ∧ (lastRec i y).cur = c ∧ Item.valid S c ∧ ¬ OutOfBudget S N (lastRec i y).Q

/-! ### The executed steps before the first exception, as a `V3Run` -/

section RunOf

open SqrtDiffusion.Complexity.V3Count

variable (N : ℕ)

/-- The rounds that execute a coarse step before the first exception (the exception bit is still false after the round). -/
def coarseRounds {n : ℕ} (x : RecHist S n) : List ℕ :=
  (List.range n).filter fun i => Exec (S := S) (N := N) (rr x) i ∧ (rr x i).cur.1 = 0 ∧ (rr x (i + 1)).exc = false

/-- The rounds that execute a boundary step before the first exception. -/
def bndRounds {n : ℕ} (x : RecHist S n) : List ℕ :=
  (List.range n).filter fun i => Exec (S := S) (N := N) (rr x) i ∧ (rr x i).cur.1 = 1 ∧ (rr x (i + 1)).exc = false

/-- The executed steps of the history before the first exception, as a `V3Run` (`V3Count.Main`): the executed coarse and
boundary steps in order, and for a coarse potential interval `p` its history `(starting point, seeds)`. -/
def runOf {n : ℕ} (x : RecHist S n) : V3Run S where
  steps := (coarseRounds (S := S) N x).map fun i => Item.toCoarse (rr x i).cur
  boundary := (bndRounds (S := S) N x).map fun i => (rr x i).cur.2.1
  q p :=
    if h : ∃ i ∈ coarseRounds (S := S) N x, Item.toCoarse (rr x i).cur = p then
      ((rr x h.choose).z, seedAt S (rr x (h.choose + 1)).sd p)
    else (0, default)

end RunOf

end SqrtDiffusion.Algorithm.V3Sampler
