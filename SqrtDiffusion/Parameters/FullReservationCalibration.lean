import SqrtDiffusion.Parameters.ScheduleScaleBounds

/-! # Source-ordered numerical calibration of the full reservation

This constants-only predicate is the exact independently approved checkpoint-5
contract. The constructor raises CW first and CL1 last, before problem data.
It does not certify any analytic, local-runtime, query-count or law obligation.
-/

namespace SqrtDiffusion.Parameters

/-- Two explicit inequalities between absolute constants, without data or execution fields. -/
def FullReservationCalibration (c : Constants) : Prop :=
  c.Cloc + 4 * c.CL2 + 2 ≤ c.CW ∧
    8 * (c.CT + (c.CW : ℝ) + (c.CL2 : ℝ) + 10) ≤ c.CL1

/-- Source order: first choose CW, then choose CL1 using that actual CW. -/
noncomputable def calibrateFullReservation (c : Constants) : Constants :=
  { c with
    CW := max c.CW (c.Cloc + 4 * c.CL2 + 2)
    CL1 := max c.CL1
      (8 * (c.CT + (max c.CW (c.Cloc + 4 * c.CL2 + 2) : ℕ) + (c.CL2 : ℝ) + 10))
    one_le_CW := c.one_le_CW.trans (le_max_left _ _)
    one_le_CL1 := c.one_le_CL1.trans (le_max_left _ _) }

theorem calibrateFullReservation_calibrated (c : Constants) :
    FullReservationCalibration (calibrateFullReservation c) :=
  ⟨le_max_right _ _, le_max_right _ _⟩

theorem calibrateFullReservation_CW_ge (c : Constants) :
    c.CW ≤ (calibrateFullReservation c).CW := le_max_left _ _

theorem calibrateFullReservation_CL1_ge (c : Constants) :
    c.CL1 ≤ (calibrateFullReservation c).CL1 := le_max_left _ _

/-- All other numerical fields are literally preserved. Proof fields are propositions. -/
theorem calibrateFullReservation_preserves (c : Constants) :
    (calibrateFullReservation c).C0 = c.C0 ∧
    (calibrateFullReservation c).CT = c.CT ∧
    (calibrateFullReservation c).Cclip = c.Cclip ∧
    (calibrateFullReservation c).ca = c.ca ∧
    (calibrateFullReservation c).CL2 = c.CL2 ∧
    (calibrateFullReservation c).Cloc = c.Cloc := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SqrtDiffusion.Parameters
