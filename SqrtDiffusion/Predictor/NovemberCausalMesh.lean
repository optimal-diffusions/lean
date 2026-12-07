import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The manuscript's dyadic-in-elapsed-time predictor mesh, measured in the
fine startup mesh unit. This file proves that its backward square offsets
are already stored, even across a block boundary.
-/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

def blockScale (b : ℕ) : ℝ := (2 : ℝ)^(b - 1)

def gridCoord (m b k : ℕ) : ℝ :=
  if b = 0 then k else blockScale b * ((m : ℝ) + k)

def gridIndex (m b k : ℕ) : ℕ := b * m + k

@[simp] theorem blockScale_zero : blockScale 0 = 1 := by simp [blockScale]
@[simp] theorem blockScale_one : blockScale 1 = 1 := by simp [blockScale]

theorem blockScale_succ_of_pos {b : ℕ} (hb : 0 < b) :
    blockScale (b+1) = 2 * blockScale b := by
  have he : b + 1 - 1 = b - 1 + 1 := by omega
  simp only [blockScale, he, pow_succ]
  ring

theorem gridCoord_block_boundary (m b : ℕ) :
    gridCoord m b m = gridCoord m (b+1) 0 := by
  by_cases hb : b = 0
  · subst b
    simp [gridCoord]
  · have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    simp only [gridCoord, hb, Nat.succ_ne_zero, ite_false, Nat.cast_zero, add_zero,
      blockScale_succ_of_pos hb0]
    ring

/-- Uniform spacing within every block; the startup and first non-startup
block have the same spacing. -/
theorem gridCoord_step (m b k : ℕ) :
    gridCoord m b (k+1) - gridCoord m b k = blockScale b := by
  by_cases hb : b = 0
  · subst b
    simp [gridCoord]
  · simp [gridCoord, hb, Nat.cast_add]
    ring

/-- The stored node index, computed with natural arithmetic only. -/
def backwardIndex (m b k a : ℕ) : ℕ :=
  if a ≤ k then gridIndex m b (k-a)
  else if b = 1 then gridIndex m 0 (m-(a-k))
  else gridIndex m (b-1) (m-2*(a-k))

/-- An offset of `a` current-cell units can be found at a previously stored
node, as long as `2a≤m`. Specializing to `a=j²` gives the causal stencil.
The witness index stays in either the current or immediately preceding
block and is no later than the current queried node. -/
theorem backward_offset_exists {m b k a : ℕ}
    (hb : 0 < b) (hk : k < m) (ha : 2*a ≤ m) :
    ∃ b' k' : ℕ,
      (b' = b ∨ b' + 1 = b) ∧ k' < m ∧
      gridIndex m b' k' ≤ gridIndex m b k ∧
      gridIndex m b' k' = backwardIndex m b k a ∧
      gridCoord m b' k' = gridCoord m b k - blockScale b * (a : ℝ) := by
  have hbne : b ≠ 0 := Nat.ne_of_gt hb
  by_cases hinside : a ≤ k
  · refine ⟨b, k-a, Or.inl rfl, by omega, ?_, by simp [backwardIndex, hinside], ?_⟩
    · unfold gridIndex
      omega
    · simp only [gridCoord, hbne, ite_false, Nat.cast_sub hinside]
      ring
  · have hit : k < a := Nat.lt_of_not_ge hinside
    have hd : a-k ≤ m := by omega
    have hdiff : 0 < a-k := by omega
    by_cases hfirst : b = 1
    · subst b
      refine ⟨0, m-(a-k), Or.inr rfl, by omega, ?_, by simp [backwardIndex, hinside], ?_⟩
      · simp only [gridIndex, Nat.zero_mul, Nat.one_mul, zero_add]
        omega
      · simp [gridCoord, blockScale, Nat.cast_sub hd, Nat.cast_sub hit.le]
        ring
    · have hb2 : 1 < b := by omega
      let p := b-1
      have hp : 0 < p := by omega
      have hpn : p ≠ 0 := Nat.ne_of_gt hp
      have hp' : p+1 = b := by omega
      have hd2 : 2*(a-k) ≤ m := by omega
      refine ⟨p, m-2*(a-k), Or.inr hp', by omega, ?_, by simp [backwardIndex, hinside, hfirst, p], ?_⟩
      · have hbase : b*m = p*m+m := by rw [← hp', Nat.add_mul, Nat.one_mul]
        unfold gridIndex
        rw [hbase]
        omega
      · have hscale : blockScale b = 2*blockScale p := by
          rw [← hp', blockScale_succ_of_pos hp]
        simp only [gridCoord, hpn, hbne, ite_false, Nat.cast_sub hd2,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hit.le, hscale]
        ring

theorem square_stencil_exists {m b k r j : ℕ}
    (hb : 0 < b) (hk : k < m) (hm : 2*r^2 ≤ m) (hj : j ≤ r) :
    ∃ b' k' : ℕ, (b' = b ∨ b' + 1 = b) ∧ k' < m ∧
      gridIndex m b' k' ≤ gridIndex m b k ∧
      gridIndex m b' k' = backwardIndex m b k (j^2) ∧
      gridCoord m b' k' = gridCoord m b k - blockScale b * (j : ℝ)^2 := by
  have hpow : j ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hj 2
  have ha : 2*j^2 ≤ m := (Nat.mul_le_mul_left 2 hpow).trans hm
  simpa only [Nat.cast_pow] using backward_offset_exists hb hk ha

/-- Extend the dyadic clock beyond its terminal index as a total function.
The paid program will only read indices at or below its terminal index. -/
def normalizedTime (m i : ℕ) : ℝ :=
  gridCoord m (i/m) (i%m)

theorem normalizedTime_index {m : ℕ} (hm : 0 < m) (b : ℕ) {k : ℕ} (hk : k < m) :
    normalizedTime m (gridIndex m b k) = gridCoord m b k := by
  unfold normalizedTime gridIndex
  rw [Nat.mul_comm b m, Nat.mul_add_div hm, Nat.mul_add_mod,
    Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, add_zero]

theorem normalizedTime_index_endpoint {m : ℕ} (hm : 0 < m) (b : ℕ) :
    normalizedTime m (gridIndex m b m) = gridCoord m b m := by
  have hn : gridIndex m b m = gridIndex m (b+1) 0 := by
    simp [gridIndex, Nat.add_mul]
  rw [hn, normalizedTime_index hm (b+1) hm, gridCoord_block_boundary]

theorem normalizedTime_step {m : ℕ} (hm : 0 < m) (i : ℕ) :
    normalizedTime m (i+1) - normalizedTime m i = blockScale (i/m) := by
  let b := i/m
  let k := i%m
  have hk : k < m := Nat.mod_lt _ hm
  have hi : gridIndex m b k = i := by
    unfold gridIndex b k
    rw [Nat.mul_comm (i/m) m, Nat.div_add_mod]
  change normalizedTime m (i+1) - normalizedTime m i = blockScale b
  rw [← hi, normalizedTime_index hm b hk]
  have hn : gridIndex m b k + 1 = gridIndex m b (k+1) := by
    simp [gridIndex, Nat.add_assoc]
  rw [hn]
  by_cases h : k+1 < m
  · rw [normalizedTime_index hm b h, gridCoord_step]
  · have he : k+1 = m := by omega
    rw [he, normalizedTime_index_endpoint hm b, ← he, gridCoord_step]

def timeUnit (H : ℝ) (m J : ℕ) : ℝ := H / ((m : ℝ) * (2 : ℝ)^J)

def elapsedTime (H : ℝ) (m J i : ℕ) : ℝ :=
  timeUnit H m J * normalizedTime m i

theorem elapsedTime_step {H : ℝ} {m : ℕ} (J i : ℕ) (hm : 0 < m) :
    elapsedTime H m J (i+1) - elapsedTime H m J i =
      timeUnit H m J * blockScale (i/m) := by
  unfold elapsedTime
  rw [← mul_sub, normalizedTime_step hm]

theorem elapsedTime_zero (H : ℝ) (m J : ℕ) :
    elapsedTime H m J 0 = 0 := by
  simp [elapsedTime, normalizedTime, gridCoord]

theorem elapsedTime_terminal (H : ℝ) {m : ℕ} (J : ℕ) (hm : 0 < m) :
    elapsedTime H m J ((J+1)*m) = H := by
  have he : (J+1)*m = gridIndex m (J+1) 0 := by simp [gridIndex]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [he]
  simp [elapsedTime, timeUnit, normalizedTime_index hm (J+1) hm, gridCoord, blockScale]
  field_simp [hmR]

theorem elapsed_square_stencil {H : ℝ} {m i r j : ℕ} (J : ℕ)
    (hm : 0 < m) (hi : m ≤ i) (hr : 2*r^2 ≤ m) (hj : j ≤ r) :
    let k := backwardIndex m (i/m) (i%m) (j^2)
    k ≤ i ∧ elapsedTime H m J k = elapsedTime H m J i -
      (elapsedTime H m J (i+1) - elapsedTime H m J i) * (j : ℝ)^2 := by
  let b := i/m
  let k := i%m
  have hb : 0 < b := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hi)
  have hk : k < m := Nat.mod_lt _ hm
  have hindex : gridIndex m b k = i := by
    unfold gridIndex b k
    rw [Nat.mul_comm (i/m) m, Nat.div_add_mod]
  obtain ⟨b', k', _, hk', hprior, hformula, hoff⟩ := square_stencil_exists hb hk hr hj
  change backwardIndex m b k (j^2) ≤ i ∧ _
  rw [← hformula]
  refine ⟨hprior.trans_eq hindex, ?_⟩
  have hcoord : normalizedTime m i = gridCoord m b k :=
    hindex ▸ normalizedTime_index hm b hk
  rw [elapsedTime_step J i hm]
  unfold elapsedTime
  change _ = _ - (timeUnit H m J * blockScale b) * (j : ℝ)^2
  rw [normalizedTime_index hm b' hk', hcoord, hoff]
  ring

end SqrtDiffusion.Predictor.NovemberCausal
