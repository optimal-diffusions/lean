import DiffusionLower.Backup.VariancePreserving
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The advertised geometric effective-variance schedule

Source: CCDR26 v2, Section 4.2, and `prop:backup-feasibility`.
These scalar definitions and bounds make no local accuracy or execution claim.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DiffusionLower.Backup

def scheduleRatio (G : ℝ) : ℝ := 1+1/G
def scheduleCount (delta T G : ℝ) : ℕ :=
  Nat.ceil (Real.log (T/delta) / Real.log (scheduleRatio G))
def scheduleTime (delta G : ℝ) (k : ℕ) : ℝ := delta * scheduleRatio G ^ k
def scheduleMean (delta G : ℝ) (k : ℕ) : ℝ := (Real.sqrt (1+scheduleTime delta G k))⁻¹
def scheduleNoiseSq (delta G : ℝ) (k : ℕ) : ℝ :=
  scheduleTime delta G k / (1+scheduleTime delta G k)
def scheduleAlpha (delta G : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((1+scheduleTime delta G k)/(1+scheduleTime delta G (k+1)))
def scheduleEta (delta G : ℝ) (k : ℕ) : ℝ := scheduleNoiseSq delta G k/G

@[simp] theorem scheduleCount_self (delta G : ℝ) : scheduleCount delta delta G = 0 := by
  simp [scheduleCount]

theorem scheduleRatio_gt_one {G : ℝ} (hG : 1 ≤ G) : 1 < scheduleRatio G := by
  unfold scheduleRatio
  have hpos : 0 < G := by linarith
  linarith [div_pos one_pos hpos]

theorem scheduleRatio_le_two {G : ℝ} (hG : 1 ≤ G) : scheduleRatio G ≤ 2 := by
  have hpos : 0 < G := by linarith
  have h := (div_le_one hpos).mpr hG
  unfold scheduleRatio
  linarith

theorem scheduleLogRatio_pos {G : ℝ} (hG : 1 ≤ G) : 0 < Real.log (scheduleRatio G) :=
  Real.log_pos (scheduleRatio_gt_one hG)

theorem scheduleLogRatio_lower {G : ℝ} (hG : 1 ≤ G) :
    1/(2*G) ≤ Real.log (scheduleRatio G) := by
  have hpos : 0 < G := by linarith
  have hx : 0 ≤ 1/G := by positivity
  have hx1 : 1/G ≤ 1 := (div_le_one hpos).mpr hG
  have hb := Real.le_log_one_add_of_nonneg hx
  have hl : (1/G)/2 ≤ 2*(1/G)/(1/G+2) := by
    apply (le_div_iff₀ (by positivity : 0 < 1/G+2)).mpr
    nlinarith
  calc
    1/(2*G) = (1/G)/2 := by ring
    _ ≤ _ := hl
    _ ≤ _ := hb

@[simp] theorem scheduleTime_zero (delta G : ℝ) : scheduleTime delta G 0 = delta := by
  simp [scheduleTime]

theorem scheduleTime_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduleTime delta G k := by
  unfold scheduleTime
  exact mul_pos hd (pow_pos (lt_trans zero_lt_one (scheduleRatio_gt_one hG)) _)

theorem scheduleTime_succ (delta G : ℝ) (k : ℕ) :
    scheduleTime delta G (k+1) = scheduleRatio G * scheduleTime delta G k := by
  unfold scheduleTime
  rw [pow_succ]
  ring

theorem scheduleTime_monotone {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) :
    Monotone (scheduleTime delta G) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [scheduleTime_succ]
  exact le_mul_of_one_le_left (scheduleTime_pos hd hG k).le (scheduleRatio_gt_one hG).le

theorem delta_le_scheduleTime {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    delta ≤ scheduleTime delta G k := by
  simpa using scheduleTime_monotone hd hG (Nat.zero_le k)

theorem scheduleLogRange_nonneg {delta T : ℝ} (hd : 0 < delta) (hT : delta ≤ T) :
    0 ≤ Real.log (T/delta) := by
  exact Real.log_nonneg ((one_le_div hd).mpr hT)

theorem log_scheduleTime {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    Real.log (scheduleTime delta G k) = Real.log delta + (k : ℝ)*Real.log (scheduleRatio G) := by
  rw [scheduleTime, Real.log_mul hd.ne' (pow_pos (lt_trans zero_lt_one
    (scheduleRatio_gt_one hG)) k).ne', Real.log_pow]

theorem scheduleCount_le {delta T G : ℝ} (hd : 0 < delta) (hT : delta ≤ T) (hG : 1 ≤ G) :
    (scheduleCount delta T G : ℝ) ≤ 2*G*Real.log (T/delta)+1 := by
  have hgp : 0 < G := by linarith
  have hl := scheduleLogRatio_pos hG
  have hL := scheduleLogRange_nonneg hd hT
  have hc := (Nat.ceil_lt_add_one (div_nonneg hL hl.le)).le
  change (scheduleCount delta T G : ℝ) ≤ _ at hc
  have hq : Real.log (T/delta)/Real.log (scheduleRatio G) ≤ 2*G*Real.log (T/delta) := by
    apply (div_le_iff₀ hl).mpr
    have hb := mul_le_mul_of_nonneg_left (scheduleLogRatio_lower hG) (by positivity : 0 ≤ 2*G)
    have hh : 1 ≤ 2*G*Real.log (scheduleRatio G) := by
      have he : 2*G*(1/(2*G))=1 := by field_simp
      rw [he] at hb
      exact hb
    nlinarith
  linarith

theorem schedule_terminal_ge {delta T G : ℝ} (hd : 0 < delta) (hT : delta ≤ T)
    (hG : 1 ≤ G) : T ≤ scheduleTime delta G (scheduleCount delta T G) := by
  have htp := hd.trans_le hT
  have hl := scheduleLogRatio_pos hG
  have hc := Nat.le_ceil (Real.log (T/delta)/Real.log (scheduleRatio G))
  have hb := (div_le_iff₀ hl).mp hc
  apply (Real.log_le_log_iff htp (scheduleTime_pos hd hG _)).mp
  change Real.log (T/delta) ≤ (scheduleCount delta T G : ℝ)*Real.log (scheduleRatio G) at hb
  have he := Real.log_div htp.ne' hd.ne'
  rw [he] at hb
  rw [log_scheduleTime hd hG]
  linarith

theorem schedule_terminal_le {delta T G : ℝ} (hd : 0 < delta) (hT : delta ≤ T)
    (hG : 1 ≤ G) :
    scheduleTime delta G (scheduleCount delta T G) ≤ scheduleRatio G*T := by
  have htp := hd.trans_le hT
  have hrp := lt_trans zero_lt_one (scheduleRatio_gt_one hG)
  have hl := scheduleLogRatio_pos hG
  have hc := (Nat.ceil_lt_add_one
    (div_nonneg (scheduleLogRange_nonneg hd hT) hl.le)).le
  change (scheduleCount delta T G : ℝ) ≤ _ at hc
  have hb := (mul_le_mul_of_nonneg_right hc hl.le)
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul, Real.log_div htp.ne' hd.ne'] at hb
  apply (Real.log_le_log_iff (scheduleTime_pos hd hG _) (mul_pos hrp htp)).mp
  rw [log_scheduleTime hd hG, Real.log_mul hrp.ne' htp.ne']
  linarith

theorem schedule_terminal_le_two {delta T G : ℝ} (hd : 0 < delta) (hT : delta ≤ T)
    (hG : 1 ≤ G) : scheduleTime delta G (scheduleCount delta T G) ≤ 2*T :=
  (schedule_terminal_le hd hT hG).trans
    (mul_le_mul_of_nonneg_right (scheduleRatio_le_two hG) (hd.trans_le hT).le)

theorem schedule_fractional_increment {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    (scheduleTime delta G (k+1)-scheduleTime delta G k)/scheduleTime delta G k = 1/G := by
  rw [scheduleTime_succ]
  unfold scheduleRatio
  field_simp [(scheduleTime_pos hd hG k).ne']
  ring

theorem schedule_fractional_sum {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      (scheduleTime delta G (k+1)-scheduleTime delta G k)/scheduleTime delta G k) = (K : ℝ)/G := by
  simp_rw [schedule_fractional_increment hd hG]
  simp [div_eq_mul_inv]

theorem schedule_fractional_sum_le {delta T G : ℝ} (hd : 0 < delta) (hT : delta ≤ T)
    (hG : 1 ≤ G) :
    (∑ k ∈ Finset.range (scheduleCount delta T G),
      (scheduleTime delta G (k+1)-scheduleTime delta G k)/scheduleTime delta G k) ≤
      2*Real.log (T/delta)+1/G := by
  rw [schedule_fractional_sum hd hG]
  have hg : 0 < G := by linarith
  apply (div_le_iff₀ hg).mpr
  have hb := scheduleCount_le hd hT hG
  have he : (2*Real.log (T/delta)+1/G)*G=2*G*Real.log (T/delta)+1 := by
    field_simp
  rwa [he]

theorem scheduleMean_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduleMean delta G k := by
  have ht := scheduleTime_pos hd hG k
  unfold scheduleMean
  positivity

theorem scheduleNoiseSq_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduleNoiseSq delta G k := by
  have ht := scheduleTime_pos hd hG k
  unfold scheduleNoiseSq
  positivity

theorem scheduleNoiseSq_lt_one {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleNoiseSq delta G k < 1 := by
  have ht := scheduleTime_pos hd hG k
  unfold scheduleNoiseSq
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem scheduleAlpha_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduleAlpha delta G k := by
  have ht := scheduleTime_pos hd hG k
  have ht' := scheduleTime_pos hd hG (k+1)
  unfold scheduleAlpha
  positivity

theorem scheduleEta_pos {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    0 < scheduleEta delta G k :=
  div_pos (scheduleNoiseSq_pos hd hG k) (by linarith)

theorem scheduleMean_sq {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleMean delta G k ^ 2 = 1/(1+scheduleTime delta G k) := by
  have ht := scheduleTime_pos hd hG k
  unfold scheduleMean
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem scheduleAlpha_sq {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleAlpha delta G k ^ 2 = (1+scheduleTime delta G k)/(1+scheduleTime delta G (k+1)) := by
  have ht := scheduleTime_pos hd hG k
  have ht' := scheduleTime_pos hd hG (k+1)
  exact Real.sq_sqrt (by positivity)

theorem schedule_effectiveVariance {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleNoiseSq delta G k / (scheduleMean delta G k)^2 = scheduleTime delta G k := by
  rw [scheduleMean_sq hd hG]
  unfold scheduleNoiseSq
  have ht := scheduleTime_pos hd hG k
  field_simp

theorem schedule_mean_recurrence {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleMean delta G (k+1) = scheduleAlpha delta G k * scheduleMean delta G k := by
  have ht := scheduleTime_pos hd hG k
  have ht' := scheduleTime_pos hd hG (k+1)
  have hs : scheduleMean delta G (k+1)^2 = (scheduleAlpha delta G k * scheduleMean delta G k)^2 := by
    rw [mul_pow, scheduleMean_sq hd hG, scheduleMean_sq hd hG, scheduleAlpha_sq hd hG]
    field_simp
  have hp := scheduleMean_pos hd hG (k+1)
  have hp' := mul_pos (scheduleAlpha_pos hd hG k) (scheduleMean_pos hd hG k)
  nlinarith

theorem schedule_noise_recurrence {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleNoiseSq delta G (k+1) =
      scheduleAlpha delta G k ^ 2 * (scheduleNoiseSq delta G k + scheduleEta delta G k) := by
  have ht := scheduleTime_pos hd hG k
  have ht' := scheduleTime_pos hd hG (k+1)
  have hgp : 0 < G := by linarith
  rw [scheduleAlpha_sq hd hG]
  unfold scheduleEta scheduleNoiseSq
  rw [scheduleTime_succ]
  unfold scheduleRatio
  field_simp

theorem scheduleEta_fraction {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    scheduleEta delta G k / scheduleNoiseSq delta G k = 1/G := by
  unfold scheduleEta
  field_simp [(scheduleNoiseSq_pos hd hG k).ne']

theorem scheduleEta_sum {delta G : ℝ} (hd : 0 < delta) (hG : 1 ≤ G) (K : ℕ) :
    (∑ k ∈ Finset.range K, scheduleEta delta G k/scheduleNoiseSq delta G k) = (K : ℝ)/G := by
  simp_rw [scheduleEta_fraction hd hG]
  simp [div_eq_mul_inv]

@[simp] theorem scheduleMean_zero (delta G : ℝ) : scheduleMean delta G 0 = earlyMean delta := by
  simp [scheduleMean, earlyMean, earlyDilation]

theorem scheduleNoiseSq_zero {delta G : ℝ} (hd : 0 < delta) :
    scheduleNoiseSq delta G 0 = earlyNoise delta ^ 2 := by
  simp only [scheduleNoiseSq, scheduleTime_zero, earlyNoise]
  rw [Real.sq_sqrt (by positivity)]

end DiffusionLower.Backup
