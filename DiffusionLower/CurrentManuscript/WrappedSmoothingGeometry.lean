import DiffusionLower.Revision20261203.PreprocessingWrappedGlobalGeometry
import DiffusionLower.CurrentManuscript.SmoothingMoment

/-! Dimension and second-moment allowances for the genuinely pre-smoothed family. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
theorem current_wrapped_dimension_budget {α C : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hC : 0≤C) (hCα : C*α≤1) :
    ∀ᶠ d : ℕ in atTop,
      let r := d/32
      let m := ⌊α*(r:ℝ)⌋₊
      let p := d-r-m
      0<r ∧ 0<m ∧ r+m+p=d ∧
      (d:ℝ)/64≤r ∧ (r:ℝ)≤d/32 ∧
      α*(d:ℝ)/128≤m ∧ (m:ℝ)≤α*r ∧ C*m≤r := by
  obtain ⟨D,hD⟩ := exists_nat_ge (max 64 (128/α))
  filter_upwards [eventually_ge_atTop D] with d hdd r m p
  have hDR : (D:ℝ)≤d := by exact_mod_cast hdd
  have hd16 : (64:ℝ)≤d := (le_max_left _ _).trans (hD.trans hDR)
  have hdα : 128/α≤(d:ℝ) := (le_max_right _ _).trans (hD.trans hDR)
  have hr8 : r*32≤d := by dsimp [r]; omega
  have hr8' : d≤r*32+31 := by dsimp [r]; omega
  have hr8R : (r:ℝ)*32≤d := by exact_mod_cast hr8
  have hr8R' : (d:ℝ)≤r*32+31 := by exact_mod_cast hr8'
  have hrlo : (d:ℝ)/64≤r := by linarith
  have hrhi : (r:ℝ)≤d/32 := by linarith
  have haD : 128≤α*(d:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).1 hdα
  have haR : 2≤α*(r:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hrlo hα.le
    linarith only [haD,H]
  have hmlo : α*(r:ℝ)/2≤m := by
    have H := Nat.lt_floor_add_one (α*(r:ℝ))
    change α*(r:ℝ)/2≤(⌊α*(r:ℝ)⌋₊:ℝ)
    linarith only [H,haR]
  have hmhi : (m:ℝ)≤α*r := Nat.floor_le (by positivity)
  have hmR : (m:ℝ)≤r := hmhi.trans (by nlinarith [mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg r)])
  have hmN : m≤r := by exact_mod_cast hmR
  have hr0 : 0<r := by
    have H : (0:ℝ)<r := by linarith
    exact_mod_cast H
  have hm0 : 0<m := by
    have H : (0:ℝ)<m := by linarith
    exact_mod_cast H
  have hsum : r+m+p=d := by dsimp [p]; omega
  refine ⟨hr0,hm0,hsum,hrlo,hrhi,?_,hmhi,?_⟩
  · have H := mul_le_mul_of_nonneg_left hrlo hα.le
    linarith only [H,hmlo]
  · calc
      C*(m:ℝ) ≤ C*(α*r) := mul_le_mul_of_nonneg_left hmhi hC
      _ = (C*α)*r := by ring
      _ ≤ r := by simpa using (mul_le_mul_of_nonneg_right hCα (Nat.cast_nonneg r))


theorem current_wrapped_smoothing_moment_budget {r m d : ℕ} {C : ℝ}
    (hR : (r:ℝ)≤d/32) (hm : (m:ℝ)≤r) (hCm : C*m≤r) :
    2*(4*log 2*r+(r:ℝ)/2+C*m)+4*log 2*(r+m:ℕ)≤d := by
  have hlog : log (2:ℝ)≤1 := by
    rw [←log_exp 1]
    exact log_le_log (by norm_num) exp_one_gt_two.le
  have hlog0 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hlog (show 0≤(r:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlog (show 0≤(m:ℝ) by positivity)
  simp only [Nat.cast_add]
  nlinarith

end DiffusionLower.CurrentManuscript
