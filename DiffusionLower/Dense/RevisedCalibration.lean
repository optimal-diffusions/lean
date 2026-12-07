import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic

/-!
# Revised Section 4: exact rare-mass calibration

These scalar lemmas match (4.7) and Theorem 4.1 of the 31-page revised
manuscript; they make no assumption on how the actual model supplies its
private-event, first-query, or finite-count certificates.
-/

noncomputable section
open scoped ENNReal

namespace DiffusionLower.Dense.RevisedCalibration

/-- The paper's private mass in (4.7), retaining the exponential remainder. -/
def mass (eps tail : ℝ) : ℝ := 16*(eps^2+tail)

/-- The paper's cutoff in (4.7), with the absolute coefficient from (4.4). -/
def cutoff (d esc A beta : ℝ) : ℝ := d*esc^2/(2*A*beta^2)

theorem mass_pos {eps tail : ℝ} (htail : 0 < tail) : 0 < mass eps tail := by
  unfold mass
  positivity

theorem sqrt_half_eq_two_sqrt_eighth {b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (b/2) = 2*Real.sqrt (b/8) := by
  have hb8 : 0 ≤ b/8 := by positivity
  have hb2 : 0 ≤ b/2 := by positivity
  have htwo : 0 ≤ 2*Real.sqrt (b/8) := by positivity
  apply le_antisymm
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) htwo).1
    rw [Real.sq_sqrt hb2]
    nlinarith [Real.sq_sqrt hb8]
  · apply (sq_le_sq₀ htwo (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hb2]
    nlinarith [Real.sq_sqrt hb8]

theorem half_eighth_root_gap {b p q : ℝ}
    (hb : 0 ≤ b) (hp : b/2 ≤ p) (hq : q ≤ b/8) :
    b/8 ≤ (Real.sqrt p - Real.sqrt q)^2 := by
  have hb8 : 0 ≤ b/8 := by positivity
  have h := sqrt_half_eq_two_sqrt_eighth hb
  have hlo : Real.sqrt (b/8) ≤ Real.sqrt p - Real.sqrt q := by
    linarith [Real.sqrt_le_sqrt hp, Real.sqrt_le_sqrt hq]
  rw [← Real.sq_sqrt hb8]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hlo)).2 hlo

theorem separation_floor {eps tail : ℝ} (heps : 0 ≤ eps) (htail : 0 ≤ tail) :
    mass eps tail/8 ≤ (max (Real.sqrt (mass eps tail/2)-eps) 0)^2 := by
  let b := mass eps tail
  have hb : 0 ≤ b := by unfold b mass; positivity
  have hb8 : 0 ≤ b/8 := by positivity
  have hε : eps ≤ Real.sqrt (b/8) := by
    apply (sq_le_sq₀ heps (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hb8]
    unfold b mass
    nlinarith
  have hscale := sqrt_half_eq_two_sqrt_eighth hb
  have hroot : Real.sqrt (b/8) ≤ max (Real.sqrt (b/2)-eps) 0 := by
    exact (show Real.sqrt (b/8) ≤ Real.sqrt (b/2)-eps by linarith).trans (le_max_left _ _)
  simpa only [Real.sq_sqrt hb8, b] using
    (sq_le_sq₀ (Real.sqrt_nonneg _) (le_max_right _ _)).2 hroot

theorem cutoff_score {d esc A beta : ℝ} (hd : 0 < d) (hA : 0 < A) (hb : 0 < beta) :
    2*A*beta^2*cutoff d esc A beta/d = esc^2 := by
  unfold cutoff
  field_simp

theorem mass_mul_cutoff {d esc eps A tail : ℝ} (hA : 0 < A) (htail : 0 < tail) :
    mass eps tail * cutoff d esc A (mass eps tail) =
      d*esc^2/(32*A*(eps^2+tail)) := by
  have hE : 0 < eps^2+tail := by positivity
  unfold mass cutoff
  field_simp
  ring

/-- The lower first-query bound 1/8 is enough for the calculation. Infinite
expected count is retained without truncation. -/
theorem count_lower_bound {d esc eps A tail : ℝ} {q : ℝ≥0∞}
    (hd : 0 < d) (hA : 0 < A) (htail : 0 < tail)
    (hβ : mass eps tail ≤ 1/2)
    (hfirst : ENNReal.ofReal (1/8 : ℝ) ≤ q)
    (hcharge : 1 ≤ cutoff d esc A (mass eps tail) →
      ENNReal.ofReal (mass eps tail/16) ≤
        ENNReal.ofReal (3/cutoff d esc A (mass eps tail)) * q) :
    ENNReal.ofReal (min (1/8 : ℝ) (1/(1536*A)) *
      max 1 (d*esc^2/(eps^2+tail))) ≤ q := by
  let b := mass eps tail
  let k := cutoff d esc A b
  let c := min (1/8 : ℝ) (1/(1536*A))
  have hb : 0 < b := mass_pos htail
  have hC : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hE : 0 < eps^2+tail := by positivity
  have hid : b*k/48 = (1/(1536*A))*(d*esc^2/(eps^2+tail)) := by
    change mass eps tail * cutoff d esc A (mass eps tail)/48 = _
    rw [mass_mul_cutoff hA htail]
    field_simp
    ring
  have htarget : ENNReal.ofReal (b*k/48) ≤ q := by
    by_cases hk : 1 ≤ k
    · by_cases htop : q = ⊤
      · simp [htop]
      · have hkp : 0 < k := zero_lt_one.trans_le hk
        have hh : ENNReal.ofReal (b/16) ≤ ENNReal.ofReal (3/k)*q := hcharge hk
        have hf : ENNReal.ofReal (3/k)*q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
        have hr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).2 hh
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ b/16 by positivity),
          ENNReal.toReal_ofReal (show 0 ≤ 3/k by positivity)] at hr
        have hpay : b*k/48 ≤ q.toReal := by
          have ht := (le_div_iff₀ hkp).1 (show b/16 ≤ (3*q.toReal)/k by
            simpa only [div_mul_eq_mul_div] using hr)
          linarith
        simpa only [ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hpay
    · have hk' : k < 1 := lt_of_not_ge hk
      have hbk : b*k ≤ b := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hk'.le hb.le
      exact (ENNReal.ofReal_le_ofReal (show b*k/48 ≤ (1/8 : ℝ) by
        have hb' : b ≤ 1/2 := hβ
        linarith)).trans hfirst
  have hc1 : c ≤ (1/8 : ℝ) := min_le_left _ _
  have hc2 : c ≤ 1/(1536*A) := min_le_right _ _
  have hGeom : 0 ≤ d*esc^2/(eps^2+tail) := by positivity
  change ENNReal.ofReal (c*max 1 (d*esc^2/(eps^2+tail))) ≤ q
  rw [mul_max_of_nonneg _ _ hC, ENNReal.ofReal_max, mul_one]
  exact max_le ((ENNReal.ofReal_le_ofReal hc1).trans hfirst)
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hGeom)).trans
      (by rwa [← hid]))

end DiffusionLower.Dense.RevisedCalibration
