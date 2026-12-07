import SqrtDiffusion.Parameters.RetainedCalibrationLogs
import SqrtDiffusion.Parameters.InitialVirtualReservationCalibration

/-! # Constants-before-data calibration for the retained approximate-score schedule

Manuscript `main_upper_v2.tex`, `eq:schedule` (2095ff) and Appendix `app:parameters`
("Order of constants").  The retained schedule is `ReferenceSchedule` of `Schedules.lean`.

## Free analysis constants

The analysis lemmas (`lem:picard-contraction`, `lem:posterior-interpolation`,
`prop:predictor-certificate`, `lem:residual-validation`, ...) are stated in the manuscript with
generic constants `C`, `C_L`, `c_ρ`, `C_est`, `C_Ω`, `≲_log`, `≪_log`.  They are not yet formalized
with explicit constants, so this file records them as *inputs* (`RetainedAnalysis`), fixed before
every numerical choice, exactly as the manuscript's order of constants prescribes ("First fix the
constants `c_ρ` and `C_*` ..., the constants of the posterior tests; then the exponents of the
polynomial losses absorbed by `≲_log`, including `C_Ω`; then `C₀`; then `C_{𝔏₂}`; ...; finally
`C_{𝔏₁}`").  Nothing in `RetainedAnalysis` asserts a margin of the schedule: the margins are the
*conclusions* proved in `RetainedCalibrationCounts.lean` and `RetainedCalibrationMargins.lean` from
the numerical calibration `RetainedCalibration`.

* `Kl ≥ 1`, `ml : ℕ`: a generic loss `Kl 𝔏₁^ml`; every `≲_log` of the manuscript is read as
  "at most `Kl 𝔏₁^ml` times" (take the maximum over the finitely many lemmas).
* `θ ∈ (0, 1/4]`: the fraction by which each `≪_log` conclusion must be small.  A consumer that
  needs a threshold (for instance `trajKLThreshold` for `J_*`) takes `θ` below it.
* `COmega`: the exponent `C_Ω` of `Ω_h`; `cRho ∈ (0,1]`, `Cgrid ≥ 48/c_ρ`: the constants of
  `eq:val-grid` (see `Predictor/ResidualValidation.lean`); `CL`, `Cest ≥ 16 CL`: the Lebesgue constant
  of `eq:val-lebesgue` and the estimate constant; `Kest ≥ 0`: the `C` of `ε_est = C E_h`;
  `Cres ≥ 1` and `Cpoly ≥ 2`: the constant and the exponent in
  `(𝔡₂ 𝔏₂)^C (ρ_*^{1-J} + 4^{-K_Pic} + τ₀/h) ≤ ε_h/(C log J_val)`.

## Order of choice (the Lean specification of Appendix `app:parameters`)

`RetainedAnalysis` ≺ `C₀` ≺ `C_{𝔏₂}` ≺ `C_clip` ≺ `C_{𝔏₁}` (the other `Constants` fields only
through `FullReservationCalibration`).  `RetainedCalibration` is a predicate on the numerical
constants whose `C_{𝔏₂}`-condition mentions only `ml, COmega`, and whose `C_{𝔏₁}`-conditions are
lower bounds on `C_{𝔏₁}` by explicit expressions of the earlier constants (hence monotone:
`retainedCal_mono_CL1`).  `calibrateRetained` makes the choice in this order.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

/-- Free analysis constants of the retained approximate-score construction, chosen before every
numerical constant.  No field is a margin of the schedule. -/
structure RetainedAnalysis where
  Kl : ℝ
  ml : ℕ
  θ : ℝ
  COmega : ℕ
  cRho : ℝ
  Cgrid : ℝ
  CL : ℝ
  Cest : ℝ
  Kest : ℝ
  Cres : ℝ
  Cpoly : ℕ
  one_le_Kl : 1 ≤ Kl
  θ_pos : 0 < θ
  θ_le_quarter : θ ≤ 1 / 4
  cRho_pos : 0 < cRho
  cRho_le_one : cRho ≤ 1
  Cgrid_ge : 48 / cRho ≤ Cgrid
  CL_pos : 0 < CL
  Cest_ge : 16 * CL ≤ Cest
  Kest_nonneg : 0 ≤ Kest
  one_le_Cres : 1 ≤ Cres
  two_le_Cpoly : 2 ≤ Cpoly

namespace RetainedAnalysis

theorem Cgrid_pos (A : RetainedAnalysis) : 0 < A.Cgrid := by
  have h : 0 < 48 / A.cRho := by have := A.cRho_pos; positivity
  linarith [A.Cgrid_ge]

theorem Cest_pos (A : RetainedAnalysis) : 0 < A.Cest := by
  have := A.CL_pos; linarith [A.Cest_ge]

theorem θ_le_one (A : RetainedAnalysis) : A.θ ≤ 1 := by linarith [A.θ_le_quarter]

/-- A concrete admissible choice of the free analysis constants (non-vacuity of the structure; a
consumer replaces it by the constants its proofs actually produce): `Kl = 1`, `ml = 0`, `θ = 1/4`,
`C_Ω = 0`, `c_ρ = 1`, `C_grid = 48`, `C_L = 11`, `C_est = 176`, `K_est = 1`, `C_res = 1`,
`C_poly = 2`. -/
def sample : RetainedAnalysis where
  Kl := 1
  ml := 0
  θ := 1 / 4
  COmega := 0
  cRho := 1
  Cgrid := 48
  CL := 11
  Cest := 176
  Kest := 1
  Cres := 1
  Cpoly := 2
  one_le_Kl := le_rfl
  θ_pos := by norm_num
  θ_le_quarter := le_rfl
  cRho_pos := by norm_num
  cRho_le_one := le_rfl
  Cgrid_ge := by norm_num
  CL_pos := by norm_num
  Cest_ge := by norm_num
  Kest_nonneg := by norm_num
  one_le_Cres := le_rfl
  two_le_Cpoly := le_rfl

end RetainedAnalysis

/-- The exponential rate `λ = C₀ log ρ_*` with the exact-score ellipse parameter `ρ_* = 1.04 = 26/25`. -/
def retainedLambda (c : Constants) : ℝ := c.C0 * Real.log (26 / 25)

theorem retainedLambda_pos (c : Constants) : 0 < retainedLambda c := by
  unfold retainedLambda
  have := c.one_le_C0
  have : 0 < Real.log (26 / 25) := Real.log_pos (by norm_num)
  positivity

theorem retainedLambda_le (c : Constants) : retainedLambda c ≤ c.C0 := by
  unfold retainedLambda
  have h1 : Real.log (26 / 25) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 26 / 25)
    linarith
  have := c.one_le_C0
  nlinarith

/-- The aggregate loss coefficient: every constant `K` multiplying a loss `𝔏₁^m` below is at most
this number (`C₀` enters through `J ≤ (C₀+1)𝔏₁`). -/
def retainedKmaster (c : Constants) (A : RetainedAnalysis) : ℝ :=
  16 * (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 + 4 * c.Cclip ^ 2 + 2 * A.Kest * A.Cest * c.C0 + 8

def retainedNodeA (c : Constants) (A : RetainedAnalysis) : ℝ :=
  Real.log (2 + 6 * A.Cgrid * c.C0) + 1

def retainedNodeB (c : Constants) (A : RetainedAnalysis) : ℝ := A.COmega + 2 + 3 * (c.CL2 : ℝ)

def retainedWideA (c : Constants) (A : RetainedAnalysis) : ℝ :=
  Real.log (8 * A.Cres * c.C0) + A.Cpoly

def retainedWideB (c : Constants) (A : RetainedAnalysis) : ℝ :=
  A.Cpoly * (2 * (c.CL2 : ℝ) + 1) + 2 + 2 * (c.CL2 : ℝ)

/-- **The numerical calibration** (constants only; no data, no execution, no analytic margin).

* `C_{𝔏₂}` is large in the free exponents `ml, COmega` (the powers of `𝔏₁` absorbed by negative
  powers of `𝔏₂ = 𝔏₁^{C_{𝔏₂}}`);
* `C_{𝔏₁}` is large in everything else: the aggregate loss coefficient (`retainedKmaster ≤ (θ/2) C_{𝔏₁}`),
  the node-margin budget of `eq:validation-node-margin` (`4 C_grid`, `8 C_grid A`, `(16 C_grid B)²`) and the
  wide-residual budget (`2C/λ`, `4A/λ`, `(8B/λ)²`), where `A, B` are the explicit constant and
  logarithm-coefficient of the displayed bounds `log(2 + ...) ≲ A + B log 𝔏₁ + 𝔏₀`. -/
def RetainedCalibration (c : Constants) (A : RetainedAnalysis) : Prop :=
  FullReservationCalibration c ∧
    2 * (A.ml + A.COmega + 4) ≤ c.CL2 ∧
    2 * retainedKmaster c A / A.θ ≤ c.CL1 ∧
    4 * A.Cgrid ≤ c.CL1 ∧
    8 * A.Cgrid * retainedNodeA c A ≤ c.CL1 ∧
    (16 * A.Cgrid * retainedNodeB c A) ^ 2 ≤ c.CL1 ∧
    2 * A.Cpoly / retainedLambda c ≤ c.CL1 ∧
    4 * retainedWideA c A / retainedLambda c ≤ c.CL1 ∧
    (8 * retainedWideB c A / retainedLambda c) ^ 2 ≤ c.CL1

/-- Source order: first `C_{𝔏₂}` (large in `ml, COmega`), then the full-reservation choice (`C_W`,
then its `C_{𝔏₁}`), and `C_{𝔏₁}` last, from the then-fixed `C₀, C_{𝔏₂}, C_clip`. -/
def calibrateRetained (c : Constants) (A : RetainedAnalysis) : Constants :=
  let powers : Constants := {c with
    CL2 := max c.CL2 (2 * (A.ml + A.COmega + 4))
    one_le_CL2 := c.one_le_CL2.trans (le_max_left _ _)}
  let full := calibrateFullReservation powers
  {full with
    CL1 := max full.CL1 (max (2 * retainedKmaster full A / A.θ)
      (max (4 * A.Cgrid) (max (8 * A.Cgrid * retainedNodeA full A)
      (max ((16 * A.Cgrid * retainedNodeB full A) ^ 2)
      (max (2 * A.Cpoly / retainedLambda full)
      (max (4 * retainedWideA full A / retainedLambda full)
        ((8 * retainedWideB full A / retainedLambda full) ^ 2)))))))
    one_le_CL1 := full.one_le_CL1.trans (le_max_left _ _)}

theorem calibrateRetained_calibrated (c : Constants) (A : RetainedAnalysis) :
    RetainedCalibration (calibrateRetained c A) A := by
  let powers : Constants := {c with
    CL2 := max c.CL2 (2 * (A.ml + A.COmega + 4))
    one_le_CL2 := c.one_le_CL2.trans (le_max_left _ _)}
  have hf := calibrateFullReservation_calibrated powers
  have hCL2 : (calibrateFullReservation powers).CL2 = max c.CL2 (2 * (A.ml + A.COmega + 4)) := rfl
  refine ⟨⟨hf.1, hf.2.trans (le_max_left _ _)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_right _ _).trans (by exact le_of_eq hCL2.symm)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))))))

/-- Every field other than `C_{𝔏₂}, C_W, C_{𝔏₁}` is literally preserved, and the three
raised constants only increase. -/
theorem calibrateRetained_preserves (c : Constants) (A : RetainedAnalysis) :
    (calibrateRetained c A).C0 = c.C0 ∧ (calibrateRetained c A).CT = c.CT ∧
      (calibrateRetained c A).Cclip = c.Cclip ∧ (calibrateRetained c A).ca = c.ca ∧
      (calibrateRetained c A).Cloc = c.Cloc := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem calibrateRetained_ge (c : Constants) (A : RetainedAnalysis) :
    c.CL2 ≤ (calibrateRetained c A).CL2 ∧ c.CW ≤ (calibrateRetained c A).CW ∧
      c.CL1 ≤ (calibrateRetained c A).CL1 := by
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_left _ _)

/-- Only lower bounds on `C_{𝔏₁}` occur in the calibration: raising `C_{𝔏₁}` (and nothing else)
keeps it. -/
theorem retainedCal_mono_CL1 {c : Constants} {A : RetainedAnalysis} (hc : RetainedCalibration c A)
    (c' : Constants) (h0 : c'.C0 = c.C0) (h2 : c'.CL2 = c.CL2) (hcl : c'.Cclip = c.Cclip)
    (hT : c'.CT = c.CT) (hW : c'.CW = c.CW) (hloc : c'.Cloc = c.Cloc) (h1 : c.CL1 ≤ c'.CL1) :
    RetainedCalibration c' A := by
  obtain ⟨⟨hf1, hf2⟩, hb, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have e1 : retainedKmaster c' A = retainedKmaster c A := by
    unfold retainedKmaster; rw [h0, hcl]
  have e2 : retainedNodeA c' A = retainedNodeA c A := by unfold retainedNodeA; rw [h0]
  have e3 : retainedNodeB c' A = retainedNodeB c A := by unfold retainedNodeB; rw [h2]
  have e4 : retainedLambda c' = retainedLambda c := by unfold retainedLambda; rw [h0]
  have e5 : retainedWideA c' A = retainedWideA c A := by unfold retainedWideA; rw [h0]
  have e6 : retainedWideB c' A = retainedWideB c A := by unfold retainedWideB; rw [h2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hloc, h2, hW]; exact hf1
  · rw [hT, hW, h2]; exact hf2.trans h1
  · rw [h2]; exact hb
  · rw [e1]; exact h3.trans h1
  · exact h4.trans h1
  · rw [e2]; exact h5.trans h1
  · rw [e3]; exact h6.trans h1
  · rw [e4]; exact h7.trans h1
  · rw [e4, e5]; exact h8.trans h1
  · rw [e4, e6]; exact h9.trans h1

/-! ### Consequences of the calibration for the scales -/

namespace Common
variable (p : Common) (A : RetainedAnalysis)

theorem retainedCal_CL1_le_L1 : p.constants.CL1 ≤ p.L1 := p.reservation_CL1_le_L1

theorem retainedCal_hundred_le_L1 (hc : RetainedCalibration p.constants A) : 104 ≤ p.L1 := by
  have h1 := hc.1.2
  have hCT := p.constants.one_le_CT
  have hW : (1 : ℝ) ≤ p.constants.CW := by exact_mod_cast p.constants.one_le_CW
  have h2 : (1 : ℝ) ≤ p.constants.CL2 := by exact_mod_cast p.constants.one_le_CL2
  have hCL : 104 ≤ p.constants.CL1 := by linarith
  exact hCL.trans p.reservation_CL1_le_L1

theorem retainedCal_sixteen_le_L2 (hc : RetainedCalibration p.constants A) : 16 ≤ p.L2 :=
  (p.initialVirtual_reservation_ranges hc.1).2

/-- `L1 ≥ CL1`, so every `K ≤ (θ/2) CL1` satisfies `K ≤ (θ/2) 𝔏₁`. -/
theorem retainedCal_K_le (hc : RetainedCalibration p.constants A) {K : ℝ}
    (hK : K ≤ retainedKmaster p.constants A) : K ≤ (A.θ / 2) * p.L1 := by
  have h := hc.2.2.1
  have hθ := A.θ_pos
  have h' : retainedKmaster p.constants A ≤ (A.θ / 2) * p.constants.CL1 := by
    rw [div_le_iff₀ hθ] at h
    nlinarith
  calc K ≤ retainedKmaster p.constants A := hK
    _ ≤ (A.θ / 2) * p.constants.CL1 := h'
    _ ≤ (A.θ / 2) * p.L1 := mul_le_mul_of_nonneg_left p.reservation_CL1_le_L1 (by positivity)

theorem retainedCal_K_le_θ (hc : RetainedCalibration p.constants A) {K : ℝ}
    (hK : K ≤ retainedKmaster p.constants A) : K ≤ A.θ * p.L1 := by
  have := p.retainedCal_K_le A hc hK
  have hL := p.L1_pos
  have hθ := A.θ_pos
  nlinarith

theorem retainedCal_CL2_ge (hc : RetainedCalibration p.constants A) :
    2 * (A.ml + A.COmega + 4) ≤ p.constants.CL2 := hc.2.1

end Common
end SqrtDiffusion.Parameters
