import DiffusionLower.SquareRoot.Grid
import Mathlib.Tactic

/-! # Absolute window constants and their finite-parameter inequalities -/

namespace DiffusionLower.SquareRoot
noncomputable section

/-- A common fixed prefactor absorbs both outside-window estimates. -/
def windowPrefactor (t0 Ctail : ℝ) : ℝ :=
  1 + 288 / t0 + 3 * (288 / t0) * Ctail

def windowExponent (t0 Ctail : ℝ) : ℝ := 4 + windowPrefactor t0 Ctail

/-- The window constant is chosen before every problem parameter. -/
def windowConstant (t0 Ctail ctail : ℝ) : ℝ :=
  Real.sqrt (max 1 (max (windowExponent t0 Ctail) (9 * windowExponent t0 Ctail / ctail)))

def moderateCoefficient (Cwin : ℝ) : ℝ := 1 / (16 * Cwin ^ 2)

theorem logarithmicScale_ge_one {m : ℕ} (hm : 1 ≤ m) {esc : ℝ}
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) : 1 ≤ logarithmicScale m esc := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ (m : ℝ) / esc := (le_div_iff₀ hesc).mpr (by linarith)
  exact le_add_of_nonneg_right (Real.log_nonneg hr)

theorem windowPrefactor_pos {t0 Ctail : ℝ} (ht0 : 0 < t0) (hC : 0 ≤ Ctail) :
    0 < windowPrefactor t0 Ctail := by unfold windowPrefactor; positivity

theorem windowConstant_bounds {t0 Ctail ctail : ℝ} (ht0 : 0 < t0)
    (hC : 0 ≤ Ctail) (hc : 0 < ctail) :
    1 ≤ windowConstant t0 Ctail ctail ∧
      windowExponent t0 Ctail ≤ (windowConstant t0 Ctail ctail) ^ 2 ∧
      windowExponent t0 Ctail ≤ ctail * (windowConstant t0 Ctail ctail) ^ 2 / 9 := by
  have hP := windowPrefactor_pos ht0 hC
  have hmax : 0 ≤ max (1 : ℝ)
      (max (windowExponent t0 Ctail) (9 * windowExponent t0 Ctail / ctail)) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hsq : (windowConstant t0 Ctail ctail) ^ 2 =
      max 1 (max (windowExponent t0 Ctail) (9 * windowExponent t0 Ctail / ctail)) :=
    Real.sq_sqrt hmax
  have hge1 : 1 ≤ (windowConstant t0 Ctail ctail) ^ 2 := by rw [hsq]; exact le_max_left _ _
  have hgeA : windowExponent t0 Ctail ≤ (windowConstant t0 Ctail ctail) ^ 2 := by
    rw [hsq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hge9 : 9 * windowExponent t0 Ctail / ctail ≤
      (windowConstant t0 Ctail ctail) ^ 2 := by
    rw [hsq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, hgeA, ?_⟩
  · have hn : 0 ≤ windowConstant t0 Ctail ctail := Real.sqrt_nonneg _
    nlinarith
  · have h := (div_le_iff₀ hc).mp hge9
    nlinarith

/-- Both polynomial prefactors are controlled by the source precision logarithm. -/
theorem logarithmicScale_polynomial_bounds {m : ℕ} (hm : 1 ≤ m) {esc : ℝ}
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) :
    (m : ℝ) / esc ^ 2 ≤ Real.exp (2 * logarithmicScale m esc) ∧
      (m : ℝ) ^ 2 ≤ Real.exp (2 * logarithmicScale m esc) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < (m : ℝ) / esc := div_pos (by linarith) hesc
  have heq : Real.exp (2 * Real.log ((m : ℝ) / esc)) = ((m : ℝ) / esc) ^ 2 := by
    rw [show (2 : ℝ) * Real.log ((m : ℝ) / esc) =
      Real.log ((m : ℝ) / esc) + Real.log ((m : ℝ) / esc) by ring,
      Real.exp_add, Real.exp_log hr, ← pow_two]
  have he : ((m : ℝ) / esc) ^ 2 ≤ Real.exp (2 * logarithmicScale m esc) := by
    rw [← heq]
    apply Real.exp_le_exp.mpr
    unfold logarithmicScale
    linarith
  constructor
  · apply le_trans _ he
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg esc)
  · apply le_trans _ he
    have hratio : (m : ℝ) ≤ (m : ℝ) / esc := (le_div_iff₀ hesc).mpr
      (mul_le_of_le_one_right (by linarith) hesc1)
    exact pow_le_pow_left₀ (by linarith) hratio 2

/-- All geometric window inequalities follow from the literal moderate regime. -/
theorem moderate_window_bounds {m : ℕ} (hm : 1 ≤ m) {esc Cwin : ℝ}
    (hesc : 0 < esc) (hesc1 : esc ≤ 1) (hC : 1 ≤ Cwin)
    (hmoderate : logarithmicScale m esc ≤ moderateCoefficient Cwin * m) :
    1 ≤ windowWidth m esc Cwin ∧
      windowWidth m esc Cwin ≤ (m : ℝ) / 4 ∧
      4 * Cwin ^ 2 * logarithmicScale m esc ≤ windowWidth m esc Cwin ∧
      (windowWidth m esc Cwin) ^ 2 / m = Cwin ^ 2 * logarithmicScale m esc := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hL := logarithmicScale_ge_one hm hesc hesc1
  have hC0 : 0 < Cwin := by linarith
  have hden : 0 < 16 * Cwin ^ 2 := by positivity
  have hmoderate' : 16 * Cwin ^ 2 * logarithmicScale m esc ≤ m := by
    have hh := hmoderate
    unfold moderateCoefficient at hh
    have hh' : logarithmicScale m esc ≤ (m : ℝ) / (16 * Cwin ^ 2) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hh
    nlinarith [(le_div_iff₀ hden).mp hh']
  have hw0 : 0 ≤ windowWidth m esc Cwin := by unfold windowWidth; positivity
  have hwsq : (windowWidth m esc Cwin) ^ 2 = Cwin ^ 2 * m * logarithmicScale m esc := by
    unfold windowWidth logarithmicScale
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hwidth1 : 1 ≤ windowWidth m esc Cwin := by
    have hs : 1 ≤ (windowWidth m esc Cwin) ^ 2 := by
      rw [hwsq]
      nlinarith [mul_nonneg (show 0 ≤ Cwin ^ 2 - 1 by nlinarith) (show 0 ≤ (m : ℝ) * logarithmicScale m esc by positivity)]
    nlinarith
  have hwidthUpper : windowWidth m esc Cwin ≤ (m : ℝ) / 4 := by
    have hh := mul_le_mul_of_nonneg_right hmoderate' hm0.le
    nlinarith [hwsq]
  have hwidthLower : 4 * Cwin ^ 2 * logarithmicScale m esc ≤ windowWidth m esc Cwin := by
    have hh := mul_le_mul_of_nonneg_left hmoderate'
      (show 0 ≤ Cwin ^ 2 * logarithmicScale m esc by positivity)
    nlinarith [hwsq, mul_nonneg (sq_nonneg Cwin) (show 0 ≤ logarithmicScale m esc by linarith)]
  refine ⟨hwidth1, hwidthUpper, hwidthLower, ?_⟩
  rw [hwsq]
  field_simp


/-- A fixed prefactor is absorbed uniformly once the precision logarithm is at least one. -/
theorem calibrated_exponential_le {m : ℕ} (hm : 1 ≤ m) {esc P : ℝ}
    (hP : 0 < P) (hL : 1 ≤ logarithmicScale m esc)
    (hmexp : (m : ℝ) ^ 2 ≤ Real.exp (2 * logarithmicScale m esc)) :
    P * Real.exp (-(P + 2) * logarithmicScale m esc) ≤ ((m : ℝ) ^ 2)⁻¹ := by
  have hdecay : P * Real.exp (-P * logarithmicScale m esc) ≤ 1 := by
    calc
      _ ≤ P * Real.exp (-P) := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ 1 := by
        have h := Real.add_one_le_exp P
        have hp : P ≤ Real.exp P := by linarith
        rw [Real.exp_neg]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hp)
  have hproduct : (P * Real.exp (-(P + 2) * logarithmicScale m esc)) * (m : ℝ)^2 ≤ 1 := by
    calc
      _ ≤ (P * Real.exp (-(P + 2) * logarithmicScale m esc)) *
          Real.exp (2 * logarithmicScale m esc) :=
        mul_le_mul_of_nonneg_left hmexp (by positivity)
      _ = P * Real.exp (-P * logarithmicScale m esc) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 1 := hdecay
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← one_div ((m : ℝ)^2)]
  exact (le_div_iff₀ (sq_pos_of_pos hm0)).mpr (by simpa using hproduct)

/-- The literal information-tail scale after the source's strict-boundary slack. -/
def windowTail (m : ℕ) (w Ctail ctail : ℝ) : ℝ :=
  Ctail * Real.exp (-ctail * min ((w / 3) ^ 2 / m) (w / 3))

set_option maxHeartbeats 1000000 in
/-- Scalar calibration of both exact below/above-window probability expressions. -/
theorem calibrated_outside_window_bounds {m : ℕ} (hm : 1 ≤ m)
    {esc t0 t Ctail ctail : ℝ} (hesc : 0 < esc) (hesc1 : esc ≤ 1)
    (ht0 : 0 < t0) (ht : t0 / 2 < t) (hCt : 0 ≤ Ctail) (hct : 0 < ctail)
    (hmoderate : logarithmicScale m esc ≤
      moderateCoefficient (windowConstant t0 Ctail ctail) * m) :
    let w := windowWidth m esc (windowConstant t0 Ctail ctail)
    let b := esc ^ 2 * t / (144 * m)
    Real.exp (-w / 2) + windowTail m w Ctail ctail / b ≤ ((m : ℝ)^2)⁻¹ ∧
      (Real.exp (-w / 4) + 2 * windowTail m w Ctail ctail) / b ≤ ((m : ℝ)^2)⁻¹ := by
  dsimp only
  let C := windowConstant t0 Ctail ctail
  let P := windowPrefactor t0 Ctail
  let A := windowExponent t0 Ctail
  let L := logarithmicScale m esc
  let w := windowWidth m esc C
  let b := esc ^ 2 * t / (144 * m)
  let B := 288 / t0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have htpos : 0 < t := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hP : 0 < P := windowPrefactor_pos ht0 hCt
  have hL : 1 ≤ L := logarithmicScale_ge_one hm hesc hesc1
  obtain ⟨hC, hCA, hctCA⟩ := windowConstant_bounds ht0 hCt hct
  obtain ⟨hw1, hwUpper, hwLower, hwSq⟩ := moderate_window_bounds hm hesc hesc1 hC hmoderate
  have hb : 0 < b := by dsimp [b]; positivity
  have hpoly := logarithmicScale_polynomial_bounds hm hesc hesc1
  have hwA : A * L ≤ w / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hCA (show 0 ≤ L by linarith)
    dsimp [A, C, L, w] at *
    nlinarith [hwLower]
  have hTail : windowTail m w Ctail ctail ≤ Ctail * Real.exp (-A * L) := by
    unfold windowTail
    apply mul_le_mul_of_nonneg_left _ hCt
    apply Real.exp_le_exp.mpr
    have hmin : min ((w / 3) ^ 2 / m) (w / 3) = (w / 3) ^ 2 / m := by
      apply min_eq_left
      apply (div_le_iff₀ hm0).mpr
      have hw0 : 0 ≤ w := by dsimp [w]; linarith
      dsimp [w] at *
      nlinarith [hwUpper]
    rw [hmin]
    have hsq : (w / 3) ^ 2 / m = C ^ 2 * L / 9 := by
      have hh := hwSq
      change w ^ 2 / m = C ^ 2 * L at hh
      calc
        _ = (w ^ 2 / m) / 9 := by ring
        _ = _ := by rw [hh]
    rw [hsq]
    have hmul := mul_le_mul_of_nonneg_right hctCA (show 0 ≤ L by linarith)
    dsimp [A, C] at *
    nlinarith
  have he2 : Real.exp (-w / 2) ≤ Real.exp (-A * L) := by
    apply Real.exp_le_exp.mpr
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    linarith
  have he4 : Real.exp (-w / 4) ≤ Real.exp (-A * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hinvt : t⁻¹ ≤ 2 / t0 := by
    rw [← one_div t]
    apply (div_le_div_iff₀ htpos ht0).mpr
    linarith
  have hinvb : b⁻¹ ≤ B * Real.exp (2 * L) := by
    calc
      _ = (144 * m / esc ^ 2) * t⁻¹ := by dsimp [b]; field_simp
      _ ≤ (144 * m / esc ^ 2) * (2 / t0) :=
        mul_le_mul_of_nonneg_left hinvt (by positivity)
      _ = B * ((m : ℝ) / esc ^ 2) := by dsimp [B]; ring
      _ ≤ B * Real.exp (2 * L) := mul_le_mul_of_nonneg_left hpoly.1 hB.le
  have hcommon : P * Real.exp (-(A - 2) * L) ≤ ((m : ℝ)^2)⁻¹ := by
    have hh := calibrated_exponential_le hm hP hL hpoly.2
    convert hh using 1
    dsimp [A, windowExponent, P]
    congr 2
    ring
  have hPeq : P = 1 + B + 3 * B * Ctail := rfl
  have hlowPref : 1 + B * Ctail ≤ P := by rw [hPeq]; nlinarith [mul_nonneg hB.le hCt]
  have hhighPref : B * (1 + 2 * Ctail) ≤ P := by rw [hPeq]; nlinarith [mul_nonneg hB.le hCt]
  constructor
  · change Real.exp (-w / 2) + windowTail m w Ctail ctail / b ≤ _
    apply le_trans _ hcommon
    calc
      _ ≤ Real.exp (-A * L) + (Ctail * Real.exp (-A * L)) *
          (B * Real.exp (2 * L)) := by
        rw [div_eq_mul_inv]
        exact add_le_add he2 (mul_le_mul hTail hinvb (inv_nonneg.mpr hb.le) (by positivity))
      _ ≤ (1 + B * Ctail) * Real.exp (-(A - 2) * L) := by
        have he : Real.exp (-A * L) ≤ Real.exp (-(A - 2) * L) :=
          Real.exp_le_exp.mpr (by linarith)
        have heq : Real.exp (-A * L) * Real.exp (2 * L) =
            Real.exp (-(A - 2) * L) := by rw [← Real.exp_add]; congr 1; ring
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hlowPref (Real.exp_pos _).le
  · change (Real.exp (-w / 4) + 2 * windowTail m w Ctail ctail) / b ≤ _
    apply le_trans _ hcommon
    calc
      _ ≤ (Real.exp (-A * L) + 2 * (Ctail * Real.exp (-A * L))) *
          (B * Real.exp (2 * L)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (add_le_add he4 (by linarith [hTail])) hinvb
          (inv_nonneg.mpr hb.le) (by positivity)
      _ = (B * (1 + 2 * Ctail)) * Real.exp (-(A - 2) * L) := by
        calc
          _ = (B * (1 + 2 * Ctail)) * (Real.exp (-A * L) * Real.exp (2 * L)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hhighPref (Real.exp_pos _).le

end
end DiffusionLower.SquareRoot
