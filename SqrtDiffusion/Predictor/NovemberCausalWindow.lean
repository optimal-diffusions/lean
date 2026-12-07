import SqrtDiffusion.Predictor.NovemberCausalPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The physical Taylor window stays in the prescribed horizon and at least
halfway up the current dyadic block's lower endpoint. -/

open Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

theorem elapsedTime_startup (H : ℝ) {m : ℕ} (J : ℕ) (hm : 0 < m) :
    elapsedTime H m J m = H / (2 : ℝ)^J := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hi : m = gridIndex m 1 0 := by simp [gridIndex]
  have hn : normalizedTime m m = (m : ℝ) := by
    calc
      _ = normalizedTime m (gridIndex m 1 0) := congrArg (normalizedTime m) hi
      _ = _ := by rw [normalizedTime_index hm 1 hm]; simp [gridCoord]
  unfold elapsedTime timeUnit
  rw [hn]
  field_simp [hmR]

/-- Source's left-boundary and radius estimates for the current Taylor
window. `τmin` is the left edge of the current dyadic block. -/
theorem square_window_geometry
    {H : ℝ} (hH : 0 < H) {m J r i : ℕ} (hm : 0 < m) (hr0 : 0 < r)
    (hr : 2*r^2 ≤ m) (hi : m ≤ i) (hiN : i < (J+1)*m) :
    let s := elapsedTime H m J i
    let d := elapsedTime H m J (i+1)-s
    let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
    0 < τmin ∧ d*(m : ℝ) = τmin ∧
      ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        τmin/2 ≤ s+d*θ ∧ s+d*θ ≤ H ∧ |s+d*θ-s| ≤ (r : ℝ)^2*d := by
  let s := elapsedTime H m J i
  let d := elapsedTime H m J (i+1)-s
  let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := sub_pos.mpr (elapsedTime_lt_succ hH hm J i)
  have he : d * (m : ℝ) = τmin := by
    change (elapsedTime H m J (i+1) - elapsedTime H m J i)*_ = _
    rw [elapsedTime_step J i hm]
  have hrR : 2 * (r : ℝ)^2 ≤ (m : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show 1 ≤ r by omega)
  have hrSq : 1 ≤ (r : ℝ)^2 := by nlinarith
  have hb := (Nat.le_div_iff_mul_le hm).mpr (show 1*m ≤ i by simpa using hi)
  have hc : normalizedTime m i = gridCoord m (i/m) (i%m) := rfl
  have hs : s = d * ((m : ℝ)+(i%m : ℕ)) := by
    unfold s elapsedTime
    rw [hc]
    simp only [gridCoord, Nat.ne_of_gt hb, ite_false]
    change _ = (elapsedTime H m J (i+1) - elapsedTime H m J i) * _
    rw [elapsedTime_step J i hm]
    ring
  have hsmin : τmin ≤ s := by
    rw [← he, hs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hd.le
  have hnext : elapsedTime H m J (i+1) ≤ H := by
    have hmono := (strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)).monotone
    exact (hmono (Nat.succ_le_of_lt hiN)).trans_eq (elapsedTime_terminal H J hm)
  refine ⟨?_, he, ?_⟩
  · change 0 < τmin
    rw [← he]
    exact mul_pos hd hmR
  intro θ hθ
  have hlo := mul_le_mul_of_nonneg_left hθ.1 hd.le
  have hrs := mul_le_mul_of_nonneg_left hrR hd.le
  have hup := mul_le_mul_of_nonneg_left hθ.2 hd.le
  refine ⟨by nlinarith, ?_, ?_⟩
  · have hsd : s+d = elapsedTime H m J (i+1) := by dsimp [d]; ring
    have h2 : s+d*θ ≤ s+d := by linarith
    exact h2.trans (hsd.symm ▸ hnext)
  · have hθabs : |θ| ≤ (r : ℝ)^2 := abs_le.mpr ⟨hθ.1,hθ.2.trans hrSq⟩
    rw [show s+d*θ-s = d*θ by ring, abs_mul, abs_of_pos hd, mul_comm]
    exact mul_le_mul_of_nonneg_right hθabs hd.le

end SqrtDiffusion.Predictor.NovemberCausal
