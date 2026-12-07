import SqrtDiffusion.Algorithm.Execution.ExactCoarsePrecorrectorExecution
import SqrtDiffusion.Algorithm.ExactFullReservation

/-! # Source-ordered reservation for the implemented pre-corrector work only

The unused half is not a theorem about a missing corrector's running time.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution

/-- The unchanged exact fine predictor count. -/
def dispatchFineCost (J : ℕ) : ℕ := 1 + J * (J - 1)

/-- The unchanged full coarse pre-corrector count. -/
def dispatchCoarseCost (J : ℕ) : ℕ := 2 * J^4 + 3 * J^3 + 2 * J + 2

theorem dispatchFineCost_le_coarse (J : ℕ) : dispatchFineCost J ≤ dispatchCoarseCost J := by
  have hj : J * (J - 1) ≤ J^2 := by simpa [pow_two] using Nat.mul_le_mul_left J (Nat.sub_le J 1)
  have hpow : J^2 ≤ J^4 + 1 := by nlinarith [sq_nonneg (J^2 : ℤ)]
  unfold dispatchFineCost dispatchCoarseCost
  omega

theorem dispatchCoarseCost_le_nine_pow {J : ℕ} (hJ : 1 ≤ J) : dispatchCoarseCost J ≤ 9 * J^4 := by
  have h1 : 1 ≤ J^4 := one_le_pow₀ hJ
  have hj : J ≤ J^4 := le_self_pow₀ hJ (by decide)
  have h3 : J^3 ≤ J^4 := Nat.pow_le_pow_right hJ (by decide)
  unfold dispatchCoarseCost
  omega

end SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.Parameters

/-- Constants only: no local program, accuracy or sampler certificate is a field. -/
def PrecorrectorCalibration (c : Constants) : Prop :=
  FullReservationCalibration c ∧ 5 ≤ c.Cloc ∧ 18 * (c.C0 + 1)^4 ≤ c.CL1

/-- Raise the local exponent first, the full-allowance exponent second, then CL1. -/
def calibratePrecorrector (c : Constants) : Constants :=
  let localConstants : Constants := { c with
    Cloc := max c.Cloc 5
    one_le_Cloc := c.one_le_Cloc.trans (le_max_left _ _) }
  let full := calibrateFullReservation localConstants
  { full with
    CL1 := max full.CL1 (18 * (c.C0 + 1)^4)
    one_le_CL1 := full.one_le_CL1.trans (le_max_left _ _) }

theorem calibratePrecorrector_calibrated (c : Constants) :
    PrecorrectorCalibration (calibratePrecorrector c) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_max_right _ _
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

theorem calibratePrecorrector_preserves (c : Constants) :
    (calibratePrecorrector c).C0 = c.C0 ∧
      (calibratePrecorrector c).CL2 = c.CL2 ∧
      (calibratePrecorrector c).CT = c.CT ∧
      (calibratePrecorrector c).Cclip = c.Cclip ∧
      (calibratePrecorrector c).ca = c.ca := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem calibratePrecorrector_ge (c : Constants) :
    c.Cloc ≤ (calibratePrecorrector c).Cloc ∧
      c.CW ≤ (calibratePrecorrector c).CW ∧
      c.CL1 ≤ (calibratePrecorrector c).CL1 := by
  exact ⟨le_max_left _ _, le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _)⟩

namespace Common
open SqrtDiffusion.Algorithm.Execution

theorem dispatch_J_le (p : Common) : (p.J : ℝ) ≤ (p.constants.C0 + 1) * p.L1 := by
  have hj := p.J_bounds.2
  have hL := p.one_lt_L1
  nlinarith

theorem dispatchCoarseCost_le_half_allowance (p : Common) (hc : PrecorrectorCalibration p.constants) :
    (dispatchCoarseCost p.J : ℝ) ≤ p.localAllowance / 2 := by
  have hb : (dispatchCoarseCost p.J : ℝ) ≤ 9 * (p.J : ℝ)^4 := by
    exact_mod_cast dispatchCoarseCost_le_nine_pow p.J_pos
  have hj : (p.J : ℝ)^4 ≤ ((p.constants.C0 + 1) * p.L1)^4 :=
    pow_le_pow_left₀ (by positivity) p.dispatch_J_le 4
  have hcoeff : 18 * (p.constants.C0 + 1)^4 ≤ p.L1 := hc.2.2.trans p.reservation_CL1_le_L1
  have hm := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg p.L1_pos.le 4)
  have hexp : p.L1^5 ≤ p.L1^p.constants.Cloc := pow_le_pow_right₀ p.one_lt_L1.le hc.2.1
  have hpoly : p.L1 * p.L1^4 = p.L1^5 := by ring
  rw [hpoly] at hm
  rw [mul_pow] at hj
  unfold localAllowance
  nlinarith

theorem dispatchFineCost_le_half_allowance (p : Common) (hc : PrecorrectorCalibration p.constants) :
    (dispatchFineCost p.J : ℝ) ≤ p.localAllowance / 2 := by
  have h : (dispatchFineCost p.J : ℝ) ≤ (dispatchCoarseCost p.J : ℝ) := by
    exact_mod_cast dispatchFineCost_le_coarse p.J
  exact h.trans (p.dispatchCoarseCost_le_half_allowance hc)

end Common
end SqrtDiffusion.Parameters
