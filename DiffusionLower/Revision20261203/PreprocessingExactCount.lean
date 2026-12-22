import DiffusionLower.Revision20261203.PreprocessingFiniteRun
import DiffusionLower.Revision20261203.PreprocessingScoreRows
import DiffusionLower.Revision20261203.PreprocessingTrainingRows

/-! Scalar-row calendar for the actual hard-family capped simulator.
All past answers are materialized in the transcript state. The calendar
does not depend on the latent vector or ask any further fresh queries. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

def exactScoreOfflineCap (M d : ℕ) : ℕ := M / (8*(d+1))

/-- The literal manuscript cap pays one read per training point and
`d+1` per admitted offline score request. -/
theorem exactScoreCap_measurement_budget (M N d : ℕ) (hN : 8*N ≤ M) :
    4*(N+(d+1)*exactScoreOfflineCap M d) ≤ M := by
  have h := Nat.div_mul_le_self M (8*(d+1))
  change 4*(N+(d+1)*(M/(8*(d+1)))) ≤ M
  have hh : 8*((d+1)*(M/(8*(d+1)))) ≤ M := by
    rwa [Nat.mul_comm (M/(8*(d+1))),Nat.mul_assoc] at h
  omega

theorem exactScoreOfflineCap_positive {M d : ℕ} (h : 8*(d+1) ≤ M) :
    0 < exactScoreOfflineCap M d :=
  Nat.div_pos h (by positivity)

variable {S : Type*} [MeasurableSpace S] {M : ℕ}

structure ScalarMeasurementStep (S : Type*) [MeasurableSpace S] (M : ℕ) where
  row : S → Euc M
  act : S × ℝ → S
  row_measurable : Measurable row
  act_measurable : Measurable act

def ScalarMeasurementStep.inactive : ScalarMeasurementStep S M :=
  ⟨fun _ => 0,Prod.fst,measurable_const,measurable_fst⟩

def scalarScheduleProgram (steps : List (ScalarMeasurementStep S M)) : AdaptiveLinearProgram S M :=
  ⟨fun i => (steps[i]?.getD ScalarMeasurementStep.inactive).row,
    fun i => (steps[i]?.getD ScalarMeasurementStep.inactive).act,
    fun i => (steps[i]?.getD ScalarMeasurementStep.inactive).row_measurable,
    fun i => (steps[i]?.getD ScalarMeasurementStep.inactive).act_measurable⟩

def ScalarMeasurementStep.run (a : ScalarMeasurementStep S M) (u : Euc M) (s : S) : S :=
  a.act (s,⟪a.row s,u⟫)

theorem scalarScheduleProgram_runState (steps : List (ScalarMeasurementStep S M))
    (u : Euc M) (s : S) (k : ℕ) :
    (scalarScheduleProgram steps).runState s u k = (steps.take k).foldl (fun s a => a.run u s) s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [AdaptiveLinearProgram.runState,ih]
    change (steps[k]?.getD ScalarMeasurementStep.inactive).run u
      ((steps.take k).foldl (fun s a => a.run u s) s) = _
    cases h : steps[k]? with
    | none =>
      have hK := List.getElem?_eq_none_iff.mp h
      simp [ScalarMeasurementStep.run, ScalarMeasurementStep.inactive,
        List.take_of_length_le hK,List.take_of_length_le (by omega : steps.length ≤ k+1)]
    | some a =>
      obtain ⟨hk,ha⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.take_succ_eq_append_getElem hk,List.foldl_append,ha]
      rfl

theorem scalarScheduleProgram_final (steps : List (ScalarMeasurementStep S M))
    (u : Euc M) (s : S) :
    (scalarScheduleProgram steps).runState s u steps.length =
      steps.foldl (fun s a => a.run u s) s := by
  rw [scalarScheduleProgram_runState,List.take_length]

end
end DiffusionLower.Revision20261203
