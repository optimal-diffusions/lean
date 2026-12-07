import DiffusionLower.Main.TradeoffLower

/-!
# Scalar calibration for the companion comparison

These are numerical statements, not sampler existence or accuracy theorems.
All constants are chosen from fixed upper-bound coefficients before any
public parameter or unknown input. The exact contract, including the rational
choice of `cxi`, was independently reviewed by sec6_branch_audit and released
by the coordinator on 2026-10-17.
-/

namespace DiffusionLower.Companion.Calibration
noncomputable section

open TradeoffLower

def envelope (Cr CH CB : ℝ) : ℝ := max 1 (max Cr (4 * CH * max 1 (CB ^ 2)))
def cxi (C : ℝ) : ℝ := 1 / (4 * (C + 1))
def logFactor (C : ℝ) : ℝ := 2 + Real.log (4 * (C + 1))
def exponent (b : ℝ) : ℝ := b + 1 / 2
def cup (C b : ℝ) : ℝ := 1 / (Real.sqrt (2 * C) * (logFactor C) ^ exponent b)
def calibratedXi (C L eps : ℝ) : ℝ := cxi C * eps / Real.sqrt L
def scoreLimit (C b D n L eps : ℝ) : ℝ :=
  cup C b * eps * Real.sqrt (n / D) / L ^ exponent b

theorem envelope_ge_one (Cr CH CB : ℝ) : 1 ≤ envelope Cr CH CB := le_max_left _ _
theorem envelope_ge_risk (Cr CH CB : ℝ) : Cr ≤ envelope Cr CH CB :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem envelope_ge_smallness (Cr CH CB : ℝ) :
    4 * CH * max 1 (CB ^ 2) ≤ envelope Cr CH CB :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem cxi_pos {C : ℝ} (hC : 1 ≤ C) : 0 < cxi C := by unfold cxi; positivity
theorem cxi_le_one {C : ℝ} (hC : 1 ≤ C) : cxi C ≤ 1 := by
  unfold cxi
  apply (div_le_one (by linarith : 0 < 4 * (C + 1))).mpr
  linarith

theorem logFactor_ge_one {C : ℝ} (hC : 1 ≤ C) : 1 ≤ logFactor C := by
  unfold logFactor
  linarith [Real.log_nonneg (show 1 ≤ 4 * (C + 1) by linarith)]

theorem exponent_pos {b : ℝ} (hb : 0 < b) : 0 < exponent b := by
  unfold exponent
  linarith

theorem cup_pos {C b : ℝ} (hC : 1 ≤ C) : 0 < cup C b := by
  have hK : 0 < logFactor C := by linarith [logFactor_ge_one hC]
  unfold cup
  positivity

theorem cup_le_one {C b : ℝ} (hC : 1 ≤ C) (hb : 0 < b) : cup C b ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2 * C) := by
    have := Real.sq_sqrt (show 0 ≤ 2 * C by linarith)
    have := Real.sqrt_nonneg (2 * C)
    nlinarith
  have hp : 1 ≤ (logFactor C) ^ exponent b :=
    Real.one_le_rpow (logFactor_ge_one hC) (exponent_pos hb).le
  unfold cup
  apply (div_le_one (by positivity)).mpr
  nlinarith

/-- The first half of the risk budget follows from the fixed rational choice. -/
theorem cxi_calibration {C : ℝ} (hC : 1 ≤ C) :
    C * logFactor C * (cxi C) ^ 2 ≤ 1 / 2 := by
  have hp : 0 < 4 * (C + 1) := by linarith
  have hK : logFactor C ≤ 4 * C + 5 := by
    unfold logFactor
    linarith [Real.log_le_sub_one_of_pos hp]
  have hsq : (cxi C) ^ 2 * (4 * (C + 1)) ^ 2 = 1 := by
    unfold cxi
    field_simp
  have hpoly : 2 * C * logFactor C ≤ (4 * (C + 1)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ C by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hpoly (sq_nonneg (cxi C))]

theorem power_identity {L b : ℝ} (hL : 0 < L) :
    L ^ (2 * b + 1) = (L ^ exponent b) ^ 2 := by
  have heq : 2 * b + 1 = exponent b * (2 : ℕ) := by unfold exponent; norm_num; ring
  rw [heq, Real.rpow_mul_natCast hL.le]

/-- The second half of the risk budget is an exact identity. -/
theorem cup_calibration {C b : ℝ} (hC : 1 ≤ C) :
    C * (logFactor C) ^ (2 * b + 1) * (cup C b) ^ 2 = 1 / 2 := by
  have hC0 : 0 < C := by linarith
  have hK : 0 < logFactor C := by linarith [logFactor_ge_one hC]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * C by positivity)
  have hp : 0 < (logFactor C) ^ exponent b := by positivity
  rw [power_identity hK]
  unfold cup
  rw [div_pow, mul_pow, hs]
  field_simp

theorem calibratedXi_pos {C L eps : ℝ} (hC : 1 ≤ C) (hL : 0 < L) (heps : 0 < eps) :
    0 < calibratedXi C L eps := by
  unfold calibratedXi
  exact div_pos (mul_pos (cxi_pos hC) heps) (Real.sqrt_pos.2 hL)

theorem calibratedXi_le {C L eps : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (heps : 0 ≤ eps) :
    calibratedXi C L eps ≤ eps := by
  have hs : 1 ≤ Real.sqrt L := by
    have := Real.sq_sqrt (show 0 ≤ L by linarith)
    have := Real.sqrt_nonneg L
    nlinarith
  unfold calibratedXi
  apply (div_le_iff₀ (by linarith : 0 < Real.sqrt L)).mpr
  exact (mul_le_of_le_one_left heps (cxi_le_one hC)).trans (by nlinarith)

private theorem accuracyLog_expand {d : ℕ} {δ eps : ℝ}
    (hd : 0 < (d : ℝ)) (hδ : 0 < δ) (heps : 0 < eps) :
    accuracyLog d δ eps = 1 + Real.log (2 * (d : ℝ)) -
      Real.log (Real.sqrt δ) - Real.log eps := by
  unfold accuracyLog
  rw [Real.log_div (mul_pos (by norm_num : (0 : ℝ) < 2) hd).ne'
    (mul_pos (Real.sqrt_pos.2 hδ) heps).ne',
    Real.log_mul (Real.sqrt_pos.2 hδ).ne' heps.ne']
  ring

/-- The literal source logarithms at the two prescribed accuracies. -/
theorem calibrated_accuracyLog {d : ℕ} {δ eps C : ℝ}
    (hC : 1 ≤ C) (hd : 0 < (d : ℝ)) (hδ : 0 < δ) (heps : 0 < eps)
    (hL : 1 ≤ accuracyLog d δ eps) :
    accuracyLog d δ (calibratedXi C (accuracyLog d δ eps) eps) =
      accuracyLog d δ eps - Real.log (cxi C) + Real.log (accuracyLog d δ eps) / 2 := by
  have hL0 : 0 < accuracyLog d δ eps := by linarith
  have hc := cxi_pos hC
  have hxi := calibratedXi_pos hC hL0 heps
  have hlogxi : Real.log (calibratedXi C (accuracyLog d δ eps) eps) =
      Real.log (cxi C) + Real.log eps - Real.log (accuracyLog d δ eps) / 2 := by
    unfold calibratedXi
    rw [Real.log_div (mul_pos hc heps).ne' (Real.sqrt_pos.2 hL0).ne',
      Real.log_mul hc.ne' heps.ne', Real.log_sqrt hL0.le]
  rw [accuracyLog_expand hd hδ hxi, hlogxi, accuracyLog_expand hd hδ heps]
  ring

theorem calibrated_accuracyLog_le {d : ℕ} {δ eps C : ℝ}
    (hC : 1 ≤ C) (hd : 0 < (d : ℝ)) (hδ : 0 < δ) (heps : 0 < eps)
    (hL : 1 ≤ accuracyLog d δ eps) :
    accuracyLog d δ (calibratedXi C (accuracyLog d δ eps) eps) ≤
      logFactor C * accuracyLog d δ eps := by
  have hL0 : 0 < accuracyLog d δ eps := by linarith
  have hlog : 0 ≤ Real.log (4 * (C + 1)) :=
    Real.log_nonneg (by linarith)
  have hc : -Real.log (cxi C) = Real.log (4 * (C + 1)) := by
    simp only [cxi, one_div, Real.log_inv, neg_neg]
  rw [calibrated_accuracyLog hC hd hδ heps hL]
  simp only [sub_eq_add_neg]
  rw [hc]
  unfold logFactor
  nlinarith [Real.log_le_sub_one_of_pos hL0,
    mul_le_mul_of_nonneg_left hL hlog]

/-- The actual upper headline's `L0` is dominated by the Section 6 logarithm;
the two logarithms are not identified. -/
theorem physical_log_le_accuracyLog {d : ℕ} {δ xi : ℝ}
    (hd : 0 < (d : ℝ)) (hδ : 0 < δ) (hxi : 0 < xi) :
    Real.log ((d : ℝ) / (Real.sqrt δ * xi)) ≤ accuracyLog d δ xi := by
  have hden : 0 < Real.sqrt δ * xi := by positivity
  have hr : 0 < (d : ℝ) / (Real.sqrt δ * xi) := div_pos hd hden
  have hm : (d : ℝ) / (Real.sqrt δ * xi) ≤ 2 * (d : ℝ) / (Real.sqrt δ * xi) := by
    gcongr
    linarith
  exact (Real.log_le_log hr hm).trans (by unfold accuracyLog; linarith)

/-- Cancellation at the calibrated score tolerance, including the real powers. -/
theorem scoreLimit_identity {C b D n L eps : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hL : 0 < L) :
    (D / n) * L ^ (2 * b + 1) * (scoreLimit C b D n L eps) ^ 2 =
      (cup C b) ^ 2 * eps ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ n / D by positivity)
  have hp : 0 < L ^ exponent b := by positivity
  unfold scoreLimit
  rw [power_identity hL, div_pow, mul_pow, mul_pow, hs]
  field_simp

/-- A direct numerical risk budget at the prescribed local score tolerance.
No sampler accuracy conclusion occurs among the hypotheses. -/
theorem risk_budget {C b D n L Lxi eps esc : ℝ}
    (hC : 1 ≤ C) (hb : 0 < b) (hD : 0 < D) (hn : 0 < n)
    (hL : 1 ≤ L) (hLxi : 1 ≤ Lxi) (hlog : Lxi ≤ logFactor C * L)
    (heps : 0 < eps) (hesc : 0 ≤ esc) (hscore : esc ≤ scoreLimit C b D n L eps) :
    C * Lxi * ((calibratedXi C L eps) ^ 2 + D / n * Lxi ^ (2 * b) * esc ^ 2) ≤
      eps ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  have hLxi0 : 0 < Lxi := by linarith
  have hK0 : 0 < logFactor C := by linarith [logFactor_ge_one hC]
  have hlim : 0 ≤ scoreLimit C b D n L eps := hesc.trans hscore
  have hs := (sq_le_sq₀ hesc hlim).mpr hscore
  have hxi : C * (logFactor C * L) * (calibratedXi C L eps) ^ 2 =
      (C * logFactor C * (cxi C) ^ 2) * eps ^ 2 := by
    unfold calibratedXi
    rw [div_pow, Real.sq_sqrt hL0.le]
    field_simp
  have hfirst : C * Lxi * (calibratedXi C L eps) ^ 2 ≤ eps ^ 2 / 2 := by
    calc
      _ ≤ C * (logFactor C * L) * (calibratedXi C L eps) ^ 2 := by gcongr
      _ = (C * logFactor C * (cxi C) ^ 2) * eps ^ 2 := hxi
      _ ≤ eps ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_right (cxi_calibration hC) (sq_nonneg eps)]
  have hexp : 0 ≤ 2 * b + 1 := by linarith
  have hp := Real.rpow_le_rpow hLxi0.le hlog hexp
  rw [Real.mul_rpow hK0.le hL0.le] at hp
  have hpower : Lxi ^ (2 * b + 1) = Lxi * Lxi ^ (2 * b) := by
    rw [Real.rpow_add hLxi0, Real.rpow_one]
    ring
  have hsecond : C * Lxi * (D / n * Lxi ^ (2 * b) * esc ^ 2) ≤ eps ^ 2 / 2 := by
    calc
      _ = C * (D / n) * Lxi ^ (2 * b + 1) * esc ^ 2 := by rw [hpower]; ring
      _ ≤ C * (D / n) * ((logFactor C) ^ (2 * b + 1) * L ^ (2 * b + 1)) *
          (scoreLimit C b D n L eps) ^ 2 := by gcongr
      _ = (C * (logFactor C) ^ (2 * b + 1)) *
          ((D / n) * L ^ (2 * b + 1) * (scoreLimit C b D n L eps) ^ 2) := by ring
      _ = (C * (logFactor C) ^ (2 * b + 1)) * ((cup C b) ^ 2 * eps ^ 2) := by
          rw [scoreLimit_identity hD hn hL0]
      _ = eps ^ 2 / 2 := by nlinarith [cup_calibration (b := b) hC]
  nlinarith

/-- The risk and original companion smallness expressions are both controlled
by the fixed envelope, with no unknown-input-dependent constant choice. -/
theorem risk_and_smallness {Cr CH CB b D n L Lxi eps esc : ℝ}
    (hCH : 0 < CH) (hb : 0 < b) (hD : 0 < D) (hn : 0 < n)
    (hL : 1 ≤ L) (hLxi : 1 ≤ Lxi)
    (hlog : Lxi ≤ logFactor (envelope Cr CH CB) * L)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (hesc : 0 ≤ esc)
    (hscore : esc ≤ scoreLimit (envelope Cr CH CB) b D n L eps) :
    Cr * Lxi * ((calibratedXi (envelope Cr CH CB) L eps) ^ 2 +
      D / n * Lxi ^ (2 * b) * esc ^ 2) ≤ eps ^ 2 ∧
    CH * ((calibratedXi (envelope Cr CH CB) L eps) ^ 2 +
      (CB * Real.sqrt (D / n) * Lxi ^ b) ^ 2 * esc ^ 2) ≤ 1 / 4 := by
  let C := envelope Cr CH CB
  let xi := calibratedXi C L eps
  let R := D / n * Lxi ^ (2 * b) * esc ^ 2
  have hC : 1 ≤ C := envelope_ge_one _ _ _
  have hLxi0 : 0 < Lxi := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbudget : C * Lxi * (xi ^ 2 + R) ≤ eps ^ 2 :=
    risk_budget hC hb hD hn hL hLxi hlog heps hesc hscore
  have hbase : C * (xi ^ 2 + R) ≤ eps ^ 2 := by
    have h : C * (xi ^ 2 + R) ≤ C * Lxi * (xi ^ 2 + R) := by
      nlinarith [mul_nonneg (show 0 ≤ C by linarith) (add_nonneg (sq_nonneg xi) hR)]
    exact h.trans hbudget
  constructor
  · change Cr * Lxi * (xi ^ 2 + R) ≤ eps ^ 2
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (envelope_ge_risk _ _ _) hLxi0.le)
      (add_nonneg (sq_nonneg xi) hR)).trans hbudget
  · have hpow : (Lxi ^ b) ^ 2 = Lxi ^ (2 * b) := by
      have h := Real.rpow_mul_natCast hLxi0.le b 2
      simpa only [Nat.cast_ofNat, mul_comm b (2 : ℝ)] using h.symm
    have hs := Real.sq_sqrt (show 0 ≤ D / n by positivity)
    have hrow : (CB * Real.sqrt (D / n) * Lxi ^ b) ^ 2 * esc ^ 2 = CB ^ 2 * R := by
      dsimp [R]
      rw [mul_pow, mul_pow, hs, hpow]
      ring
    rw [hrow]
    change CH * (xi ^ 2 + CB ^ 2 * R) ≤ 1 / 4
    have hcoeff : 4 * CH * max 1 (CB ^ 2) ≤ C := envelope_ge_smallness _ _ _
    have h1 : 4 * CH ≤ C := by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 (CB ^ 2)) (show 0 ≤ 4 * CH by positivity)
      nlinarith
    have h2 : 4 * CH * CB ^ 2 ≤ C :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 (CB ^ 2)) (show 0 ≤ 4 * CH by positivity)).trans hcoeff
    have hsmall : 4 * CH * (xi ^ 2 + CB ^ 2 * R) ≤ C * (xi ^ 2 + R) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg xi),
        mul_le_mul_of_nonneg_right h2 hR]
    nlinarith

/-- Pure count-expression comparison; no sampler/count claim is a premise. -/
theorem count_envelope {C L Lxi n cu : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hLxi : 0 ≤ Lxi) (hn : 0 ≤ n) (hcu : 0 < cu)
    (hlog : Lxi ≤ logFactor C * L) :
    n * Lxi ^ cu ≤ (logFactor C) ^ cu * n * L ^ cu := by
  have hK : 0 ≤ logFactor C := by linarith [logFactor_ge_one hC]
  have hp := Real.rpow_le_rpow hLxi hlog hcu.le
  rw [Real.mul_rpow hK (show 0 ≤ L by linarith)] at hp
  nlinarith [mul_le_mul_of_nonneg_left hp hn]

/-- Admissibility and logarithmic gates for the literal calibrated invocation. -/
theorem calibrated_parameters {d : ℕ} {C D δ eps : ℝ}
    (hC : 1 ≤ C) (hD : 2 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) :
    0 < calibratedXi C (accuracyLog d δ eps) eps ∧
      calibratedXi C (accuracyLog d δ eps) eps < 1 / 4 ∧
      1 ≤ accuracyLog d δ (calibratedXi C (accuracyLog d δ eps) eps) ∧
      accuracyLog d δ (calibratedXi C (accuracyLog d δ eps) eps) ≤
        logFactor C * accuracyLog d δ eps := by
  have hep1 : eps ≤ 1 := heps1.trans (by norm_num)
  have hL := (accuracyLog_bounds hD hDd hδ hδ1 heps hep1).1
  have hxi := calibratedXi_pos hC (by linarith) heps
  have hxile := calibratedXi_le hC hL heps.le
  have hxiquarter : calibratedXi C (accuracyLog d δ eps) eps < 1 / 4 := by linarith
  exact ⟨hxi, hxiquarter,
    (accuracyLog_bounds hD hDd hδ hδ1 hxi (by linarith)).1,
    calibrated_accuracyLog_le hC (by linarith) hδ heps hL⟩

/-- The chosen real complexity parameter in the proof of `cor:matching`. -/
def chosenBudget (C b D L eps esc : ℝ) : ℝ :=
  max (Real.sqrt D) (((cup C b)⁻¹) ^ 2 * (D * esc ^ 2 / eps ^ 2) * L ^ (2 * exponent b))

private theorem double_power {L b : ℝ} (hL : 0 < L) :
    L ^ (2 * exponent b) = (L ^ exponent b) ^ 2 := by
  simpa only [Nat.cast_ofNat, mul_comm (2 : ℝ) (exponent b)] using
    (Real.rpow_mul_natCast hL.le (exponent b) 2)

private theorem scoreLimit_square {C b D n L eps : ℝ}
    (hD : 0 < D) (hn : 0 < n) (hL : 0 < L) :
    (scoreLimit C b D n L eps) ^ 2 * (D * (L ^ exponent b) ^ 2) =
      (cup C b) ^ 2 * eps ^ 2 * n := by
  have hs := Real.sq_sqrt (show 0 ≤ n / D by positivity)
  have hp : 0 < L ^ exponent b := by positivity
  unfold scoreLimit
  rw [div_pow, mul_pow, mul_pow, hs]
  field_simp

/-- The chosen budget satisfies the exact local score gate without a lower
cutoff on the advertised score error. -/
theorem chosenBudget_score_gate {C b D L eps esc : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hL : 1 ≤ L) (heps : 0 < eps) (hesc : 0 ≤ esc) :
    esc ≤ scoreLimit C b D (chosenBudget C b D L eps esc) L eps := by
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hc := cup_pos (b := b) hC
  have hpow : 0 < L ^ exponent b := by positivity
  have hn0 : 0 < chosenBudget C b D L eps esc :=
    (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
  have hden : 0 < D * (L ^ exponent b) ^ 2 := by positivity
  have hlim : 0 ≤ scoreLimit C b D (chosenBudget C b D L eps esc) L eps := by
    unfold scoreLimit
    positivity
  apply (sq_le_sq₀ hesc hlim).mp
  have hnorm : (((cup C b)⁻¹) ^ 2 * (D * esc ^ 2 / eps ^ 2) * L ^ (2 * exponent b)) *
      ((cup C b) ^ 2 * eps ^ 2) = esc ^ 2 * (D * (L ^ exponent b) ^ 2) := by
    rw [double_power hL0]
    field_simp
  have hchosen := mul_le_mul_of_nonneg_right
    (le_max_right (Real.sqrt D)
      (((cup C b)⁻¹) ^ 2 * (D * esc ^ 2 / eps ^ 2) * L ^ (2 * exponent b)))
    (show 0 ≤ (cup C b) ^ 2 * eps ^ 2 by positivity)
  change _ ≤ chosenBudget C b D L eps esc * ((cup C b) ^ 2 * eps ^ 2) at hchosen
  rw [hnorm] at hchosen
  have hid := scoreLimit_square (C := C) (b := b) (eps := eps) hD0 hn0 hL0
  nlinarith only [hchosen, hid, hden]

/-- The global calibrated score range puts the chosen budget in the
companion's original interval `[sqrt D,D]`. -/
theorem chosenBudget_range {C b D L eps esc : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (heps : 0 < eps) (hesc : 0 ≤ esc)
    (hscore : esc ≤ cup C b * eps / L ^ exponent b) :
    Real.sqrt D ≤ chosenBudget C b D L eps esc ∧
      chosenBudget C b D L eps esc ≤ D := by
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hc := cup_pos (b := b) hC
  have hp : 0 < L ^ exponent b := by positivity
  have hs := (sq_le_sq₀ hesc (show 0 ≤ cup C b * eps / L ^ exponent b by positivity)).mpr hscore
  have hsq : esc ^ 2 * (L ^ exponent b) ^ 2 ≤ (cup C b) ^ 2 * eps ^ 2 := by
    rw [div_pow, mul_pow] at hs
    exact (le_div_iff₀ (sq_pos_of_pos hp)).mp hs
  have hsD : Real.sqrt D ≤ D := by
    have := Real.sq_sqrt hD0.le
    have := Real.sqrt_nonneg D
    nlinarith
  refine ⟨le_max_left _ _, max_le hsD ?_⟩
  have hnorm : (((cup C b)⁻¹) ^ 2 * (D * esc ^ 2 / eps ^ 2) * L ^ (2 * exponent b)) *
      ((cup C b) ^ 2 * eps ^ 2) = D * (esc ^ 2 * (L ^ exponent b) ^ 2) := by
    rw [double_power hL0]
    field_simp
  have hmult := mul_le_mul_of_nonneg_left hsq hD0.le
  have hpos : 0 < (cup C b) ^ 2 * eps ^ 2 := by positivity
  nlinarith only [hnorm, hmult, hpos]

/-- The exact budget choice gives the source logarithmic overhead in cost. -/
theorem chosenBudget_count {C b D L eps esc cu : ℝ}
    (hC : 1 ≤ C) (hb : 0 < b) (hD : 1 ≤ D) (hL : 1 ≤ L) :
    chosenBudget C b D L eps esc * L ^ cu ≤
      max 1 (((cup C b)⁻¹) ^ 2) * L ^ (2 * exponent b + cu) *
        max (Real.sqrt D) (D * esc ^ 2 / eps ^ 2) := by
  have hL0 : 0 < L := by linarith
  have hC0 := cup_pos (b := b) hC
  have hG : 1 ≤ max 1 (((cup C b)⁻¹) ^ 2) := le_max_left _ _
  have hP : 1 ≤ L ^ (2 * exponent b) := Real.one_le_rpow hL (by linarith [exponent_pos hb])
  have hQ : 0 ≤ max (Real.sqrt D) (D * esc ^ 2 / eps ^ 2) :=
    (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hn : chosenBudget C b D L eps esc ≤
      max 1 (((cup C b)⁻¹) ^ 2) * L ^ (2 * exponent b) *
        max (Real.sqrt D) (D * esc ^ 2 / eps ^ 2) := by
    apply max_le
    · have hGP : 1 ≤ max 1 (((cup C b)⁻¹) ^ 2) * L ^ (2 * exponent b) := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hGP hQ
      nlinarith [le_max_left (Real.sqrt D) (D * esc ^ 2 / eps ^ 2)]
    · have hR : 0 ≤ D * esc ^ 2 / eps ^ 2 := by positivity
      have hi : 0 ≤ ((cup C b)⁻¹) ^ 2 := by positivity
      have hM : 0 ≤ L ^ (2 * exponent b) := by positivity
      calc
        _ ≤ max 1 (((cup C b)⁻¹) ^ 2) * max (Real.sqrt D) (D * esc ^ 2 / eps ^ 2) *
            L ^ (2 * exponent b) := by gcongr; exact le_max_right _ _; exact le_max_right _ _
        _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ L ^ cu by positivity)
  rw [Real.rpow_add hL0]
  nlinarith only [hm]

/-- On the whole amplification curve the source score calibration follows
from a single sufficiently large fixed `Camp`. -/
theorem whole_curve_score_gate {d : ℕ} {C b D δ eps n c0 Camp : ℝ}
    (hC : 1 ≤ C) (hD : 0 < D) (hn : 0 < n) (hL : 0 < accuracyLog d δ eps)
    (heps : 0 < eps) (hc0 : 0 < c0) (hCamp : c0 / cup C b ≤ Camp) :
    curveScore d D δ eps n (exponent b) Camp c0 ≤
      scoreLimit C b D n (accuracyLog d δ eps) eps := by
  have hc := cup_pos (b := b) hC
  have hCamp0 : 0 < Camp := (div_pos hc0 hc).trans_le hCamp
  have hp : 0 < (accuracyLog d δ eps) ^ exponent b := by positivity
  have hs := Real.sqrt_pos.2 (div_pos hD hn)
  have hsn := Real.sqrt_pos.2 (div_pos hn hD)
  have hprod : Real.sqrt (D / n) * Real.sqrt (n / D) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hD.le hn.le), div_mul_div_comm]
    field_simp
    simp
  have hcoeff : c0 / Camp ≤ cup C b := by
    apply (div_le_iff₀ hCamp0).mpr
    have := (div_le_iff₀ hc).mp hCamp
    nlinarith
  unfold curveScore curveAmplification scoreLimit
  have hform : c0 * eps / (Camp * Real.sqrt (D / n) * (accuracyLog d δ eps) ^ exponent b) =
      (c0 / Camp) * eps * Real.sqrt (n / D) / (accuracyLog d δ eps) ^ exponent b := by
    field_simp
    nlinarith [hprod]
  rw [hform]
  gcongr

theorem scoreLimit_eq_neg_power {C b D n L eps : ℝ} (hL : 0 < L) :
    scoreLimit C b D n L eps =
      cup C b * eps * Real.sqrt (n / D) * L ^ (-exponent b) := by
  rw [Real.rpow_neg hL.le]
  rfl

/-- Complete scalar calibration under the original advertised parameter
gates. This is not a theorem about an unconstructed sampler: its conclusions
are the literal numerical expressions used by the companion upper bound. -/
theorem source_calibration {d : ℕ} {Cr CH CB b cu D δ eps esc n : ℝ}
    (hCH : 0 < CH) (hb : 0 < b) (hcu : 0 < cu)
    (hD : 2 ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hesc : 0 ≤ esc)
    (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hscore : esc ≤ scoreLimit (envelope Cr CH CB) b D n (accuracyLog d δ eps) eps) :
    let C := envelope Cr CH CB
    let L := accuracyLog d δ eps
    let xi := calibratedXi C L eps
    let Lxi := accuracyLog d δ xi
    0 < xi ∧ xi < 1 / 4 ∧
      Cr * Lxi * (xi ^ 2 + D / n * Lxi ^ (2 * b) * esc ^ 2) ≤ eps ^ 2 ∧
      CH * (xi ^ 2 + (CB * Real.sqrt (D / n) * Lxi ^ b) ^ 2 * esc ^ 2) ≤ 1 / 4 ∧
      n * Lxi ^ cu ≤ (logFactor C) ^ cu * n * L ^ cu := by
  have hD0 : 0 < D := by linarith
  have hn0 : 0 < n := (Real.sqrt_pos.2 hD0).trans_le hn
  have _hnD0 : 0 < D := hn0.trans_le hnD
  have hC := envelope_ge_one Cr CH CB
  have hL := (accuracyLog_bounds hD hDd hδ hδ1 heps (by linarith)).1
  obtain ⟨hxi, hxi1, hLxi, hlog⟩ := calibrated_parameters hC hD hDd hδ hδ1 heps heps1
  obtain ⟨hrisk, hsmall⟩ := risk_and_smallness hCH hb hD0 hn0 hL hLxi hlog
    heps (by linarith) hesc hscore
  exact ⟨hxi, hxi1, hrisk, hsmall, count_envelope hC hL (by linarith) hn0.le hcu hlog⟩

end
end DiffusionLower.Companion.Calibration
