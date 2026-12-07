import DiffusionLower.Companion.CachedStateSimulation

/-! # The original analytical history and finite corrector tape, pointwise

Coordinate zero is the original dummy, coordinate one is Gaussian
initialization, and row i drives the transition from coordinate i to i+1.
Every original metadata field is retained. No probability-law identity is
assumed or proved in this structural module.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace DiffusionLower.Companion.SeededHistoryLaw

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open SeededAdaptiveProgram CachedStateSimulation

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched
variable (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (N : ℕ)

theorem sourceRounds_snoc (rows : Fin (nMax S) → Row T data sched)
    (fuel start : ℕ) (hbound : start + (fuel + 1) ≤ nMax S) (r : Rec S) :
    sourceRounds T data sched prior score N rows (fuel + 1) start hbound r =
      sourceStep T data sched prior score N
        (sourceRounds T data sched prior score N rows fuel start (by omega) r)
        (rows ⟨start + fuel, by omega⟩) := by
  induction fuel generalizing start r with
  | zero => rfl
  | succ fuel ih =>
    change sourceRounds T data sched prior score N rows (fuel + 1) (start + 1) (by omega)
      (sourceStep T data sched prior score N r (rows ⟨start, by omega⟩)) = _
    rw [ih]
    change sourceStep T data sched prior score N
      (sourceRounds T data sched prior score N rows fuel (start + 1) (by omega)
        (sourceStep T data sched prior score N r (rows ⟨start, by omega⟩))) _ = _
    congr 1
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- This proof-side trajectory retains the original exception metadata. -/
def analyticalHistory (seed : Seed T data sched) : RecHist S (nMax S) :=
  fun j => if hj : j.1 = 0 then default else
    sourceRounds T data sched prior score N seed.2 (j.1 - 1) 1 (by
      have := mem_Iic.mp j.2
      omega) (initRec S seed.1)

@[simp] theorem analyticalHistory_zero (seed : Seed T data sched) :
    analyticalHistory T data sched prior score N seed ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩ = default := by
  simp [analyticalHistory]

theorem analyticalHistory_coord_pos (seed : Seed T data sched)
    (j : ℕ) (hj : 1 ≤ j) (hjmax : j ≤ nMax S) :
    analyticalHistory T data sched prior score N seed ⟨j, mem_Iic.mpr hjmax⟩ =
      sourceRounds T data sched prior score N seed.2 (j - 1) 1 (by omega) (initRec S seed.1) := by
  simp only [analyticalHistory, show j ≠ 0 by omega, dite_false]

theorem analyticalHistory_init (seed : Seed T data sched) :
    analyticalHistory T data sched prior score N seed
      ⟨1, mem_Iic.mpr (by unfold nMax; omega)⟩ = initRec S seed.1 := by
  rw [analyticalHistory_coord_pos T data sched prior score N seed 1 (by omega) (by unfold nMax; omega)]
  rfl

theorem analyticalHistory_succ (seed : Seed T data sched)
    (i : ℕ) (hi : 1 ≤ i) (himax : i < nMax S) :
    analyticalHistory T data sched prior score N seed ⟨i + 1, mem_Iic.mpr (by omega)⟩ =
      sourceStep T data sched prior score N
        (analyticalHistory T data sched prior score N seed ⟨i, mem_Iic.mpr (by omega)⟩)
        (seed.2 ⟨i, himax⟩) := by
  rw [analyticalHistory_coord_pos T data sched prior score N seed (i + 1) (by omega) (by omega),
    analyticalHistory_coord_pos T data sched prior score N seed i hi (by omega)]
  simpa only [Nat.add_sub_cancel, Nat.sub_add_cancel hi, Nat.add_comm 1] using
    sourceRounds_snoc T data sched prior score N seed.2 (i - 1) 1 (by omega) (initRec S seed.1)

/-- Only the finitely used corrector rows are retained; the rest are default. -/
def correctorTape (seed : Seed T data sched) : ℕ → CΩ T data sched :=
  fun j => if hj : j < nMax S then (seed.2 ⟨j, hj⟩).2 else default

theorem correctorTape_lt (seed : Seed T data sched) (j : ℕ) (hj : j < nMax S) :
    correctorTape T data sched seed j = (seed.2 ⟨j, hj⟩).2 := by
  simp only [correctorTape, hj, dite_true]

theorem measurable_correctorTape : Measurable (correctorTape T data sched) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < nMax S
  · simp only [correctorTape, hj, dite_true]
    exact measurable_snd.comp ((measurable_pi_apply (⟨j, hj⟩ : Fin (nMax S))).comp measurable_snd)
  · simp only [correctorTape, hj, dite_false]
    exact measurable_const

end DiffusionLower.Companion.SeededHistoryLaw
