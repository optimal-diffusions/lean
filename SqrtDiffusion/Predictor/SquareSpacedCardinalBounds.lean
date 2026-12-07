import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar finite-product bounds for cardinal weights at the square-spaced
nodes `0, -1, -4, …, -r²`. -/
noncomputable section

namespace SqrtDiffusion.Predictor.SquareSpaced
open Finset
open scoped BigOperators

private theorem prod_erase_middle {M : Type*} [CommMonoid M]
    (f : ℕ → M) (j n : ℕ) :
    (∏ k ∈ (range (j + n + 1)).erase j, f k) =
      (∏ k ∈ range j, f k) * ∏ k ∈ range n, f (j + 1 + k) := by
  have hd : Disjoint (range j) ((range n).image (fun k => j + 1 + k)) := by
    refine disjoint_left.mpr ?_
    intro k hk hs
    rw [mem_range] at hk
    obtain ⟨l, _, hl⟩ := mem_image.mp hs
    omega
  have heq : (range (j + n + 1)).erase j =
      range j ∪ (range n).image (fun k => j + 1 + k) := by
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_image]
    constructor
    · rintro ⟨hne, hk⟩
      by_cases hj : k < j
      · exact Or.inl hj
      · exact Or.inr ⟨k - (j + 1), by omega, by omega⟩
    · rintro (hk | ⟨l, hl, rfl⟩) <;> omega
  rw [heq, prod_union hd, prod_image]
  intro a _ b _ hab
  change j+1+a = j+1+b at hab
  omega

private theorem prod_factorial_real (r : ℕ) :
    (∏ k ∈ range r, ((k : ℝ) + 1)) = (r.factorial : ℝ) := by
  exact_mod_cast (Nat.factorial_eq_prod_range_add_one r).symm

private theorem factorial_mul_shift (r n : ℕ) :
    (r.factorial : ℝ) * (∏ k ∈ range n, ((r : ℝ) + 1 + k)) =
      ((r + n).factorial : ℝ) := by
  rw [← prod_factorial_real (r + n), prod_range_add, prod_factorial_real]
  congr 1
  apply prod_congr rfl
  intro k _
  push_cast
  ring

private theorem factorial_mid_square_le (j n : ℕ) :
    ((j + n).factorial : ℝ)^2 ≤ (n.factorial : ℝ) * ((j + n + j).factorial : ℝ) := by
  have hprod : (∏ k ∈ range j, ((n : ℝ) + 1 + k)) ≤
      ∏ k ∈ range j, (((j + n : ℕ) : ℝ) + 1 + k) := by
    apply prod_le_prod₀
    · intro k _
      positivity
    · intro k _
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 := factorial_mul_shift n j
  rw [Nat.add_comm n j] at h1
  have h2 := factorial_mul_shift (j+n) j
  rw [pow_two, ← h2, ← h1]
  -- Normalize the repeated middle factorial before applying the product bound.
  calc
    _ = (n.factorial : ℝ) * (∏ k ∈ range j, ((n : ℝ) + 1 + k)) *
      ((n.factorial : ℝ) * (∏ k ∈ range j, ((n : ℝ) + 1 + k))) := rfl
    _ = ((n.factorial : ℝ) *
        ((n.factorial : ℝ) * (∏ k ∈ range j, ((n : ℝ) + 1 + k)))) *
        (∏ k ∈ range j, ((n : ℝ) + 1 + k)) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

private theorem abs_difference_product (j n : ℕ) :
    (∏ k ∈ (range (j+n+1)).erase j, |(k : ℝ) - j|) =
      (j.factorial : ℝ) * n.factorial := by
  rw [prod_erase_middle]
  congr 1
  · rw [← prod_range_reflect (fun k => |(k : ℝ) - j|) j, ← prod_factorial_real]
    apply prod_congr rfl
    intro k hk
    have hkj : k < j := mem_range.mp hk
    have hsub : j - 1 - k + (k + 1) = j := by omega
    have hcast : ((j - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1) = j := by exact_mod_cast hsub
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [← prod_factorial_real]
    apply prod_congr rfl
    intro k _
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ (j : ℝ) + 1 + k - j)]
    ring

private theorem sum_product_mul_factorial (j n : ℕ) (hj : 0 < j) :
    (∏ k ∈ (range (j+n+1)).erase j, ((k : ℝ) + j)) *
      (2 * (j.factorial : ℝ)) = ((j+n+j).factorial : ℝ) := by
  have he := Finset.prod_erase_mul (range (j+n+1)) (fun k : ℕ => (k : ℝ) + j)
    (mem_range.mpr (by omega : j < j+n+1))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hh : m + (m.succ+n+1) = m.succ+n+m.succ := by omega
  have hp := factorial_mul_shift m (m.succ+n+1)
  rw [hh] at hp
  rw [← hp, Nat.factorial_succ, Nat.cast_mul]
  calc
    _ = (m.factorial : ℝ) * ((∏ k ∈ (range (m.succ+n+1)).erase m.succ,
        ((k : ℝ) + m.succ)) * ((m.succ : ℝ) + m.succ)) := by ring
    _ = _ := by
      rw [he]
      congr 1
      apply prod_congr rfl
      intro k _
      push_cast
      ring

theorem two_mul_denominator (j n : ℕ) (hj : 0 < j) :
    2 * (∏ k ∈ (range (j+n+1)).erase j, |(k : ℝ)^2 - (j : ℝ)^2|) =
      (n.factorial : ℝ) * (j+n+j).factorial := by
  have hf (k : ℕ) : |(k : ℝ)^2 - (j : ℝ)^2| = |(k : ℝ)-j| * ((k : ℝ)+j) := by
    rw [show (k : ℝ)^2 - (j : ℝ)^2 = ((k : ℝ)-j)*((k : ℝ)+j) by ring, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)+j)]
  simp only [hf, prod_mul_distrib, abs_difference_product]
  rw [← sum_product_mul_factorial j n hj]
  ring

theorem factorial_sq_le_two_mul_denominator (j n : ℕ) (hj : 0 < j) :
    ((j+n).factorial : ℝ)^2 ≤
      2 * (∏ k ∈ (range (j+n+1)).erase j, |(k : ℝ)^2 - (j : ℝ)^2|) := by
  rw [two_mul_denominator j n hj]
  exact factorial_mid_square_le j n


private theorem zero_factor_prod_bound (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (n : ℕ) :
    (∏ k ∈ range (n+1), (θ + ((k : ℝ)+1)^2) / ((k : ℝ)+1)^2) ≤
      4 * ((n : ℝ)+1) / ((n : ℝ)+2) := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    rw [prod_range_succ]
    push_cast
    let a : ℝ := (n : ℝ) + 2
    have ha : 2 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ham : 0 < (a-1)*(a+1) := mul_pos (by linarith) (by linarith)
    have ha2 : 0 < a^2 := by positivity
    have hc : (θ+a^2)/a^2 ≤ a^2/((a-1)*(a+1)) := by
      apply (div_le_div_iff₀ ha2 ham).2
      calc
        _ ≤ (1+a^2)*((a-1)*(a+1)) :=
          mul_le_mul_of_nonneg_right (by linarith) ham.le
        _ = a^2 * a^2 - 1 := by ring
        _ ≤ a^2 * a^2 := by linarith
    have hn : 0 ≤ (θ+a^2)/a^2 := by positivity
    calc
      _ ≤ (4*((n : ℝ)+1)/((n : ℝ)+2)) * ((θ+a^2)/a^2) := by
        have he : ((n : ℝ)+1+1) = a := by dsimp [a]; ring
        simpa only [he] using mul_le_mul_of_nonneg_right ih hn
      _ ≤ (4*((n : ℝ)+1)/((n : ℝ)+2)) * (a^2/((a-1)*(a+1))) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
        dsimp [a]
        have h₁ : ((n : ℝ)+1) ≠ 0 := by positivity
        have h₂ : ((n : ℝ)+2) ≠ 0 := by positivity
        have h₃ : ((n : ℝ)+3) ≠ 0 := by positivity
        have h₄ : ((n : ℝ)+2-1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h₅ : ((n : ℝ)+2+1) ≠ 0 := by positivity
        field_simp [h₁, h₂, h₃, h₄, h₅]
        ring

private theorem sum_inverse_square_cap (n : ℕ) :
    (∑ k ∈ range (n+1), (((k : ℝ)+1)^2)⁻¹) ≤ 2 - ((n : ℝ)+1)⁻¹ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    let a : ℝ := (n : ℝ)+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : a ≤ a + 1 := by linarith
    have hc : ((a+1)^2)⁻¹ ≤ (a*(a+1))⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have he : (a*(a+1))⁻¹ = a⁻¹ - (a+1)⁻¹ := by field_simp; ring
    have h1 : (n : ℝ)+1+1 = a+1 := rfl
    rw [h1]
    linarith

private theorem prod_div_real {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ k ∈ s, a k / b k) = (∏ k ∈ s, a k) / (∏ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, prod_insert hk, ih, div_mul_div_comm]

def num (r j : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ (range (r+1)).erase j, (θ + (k : ℝ)^2)

def den (r j : ℕ) : ℝ :=
  ∏ k ∈ (range (r+1)).erase j, |(k : ℝ)^2 - (j : ℝ)^2|

private theorem num_nonneg (r j : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    0 ≤ num r j θ := by
  unfold num
  exact prod_nonneg fun k _ => by positivity

private theorem den_zero (r : ℕ) : den r 0 = (r.factorial : ℝ)^2 := by
  unfold den
  have h := prod_erase_middle (fun k => |(k : ℝ)^2 - (0 : ℝ)^2|) 0 r
  simp only [zero_add, prod_range_zero, one_mul] at h
  rw [Nat.cast_zero, h, ← prod_factorial_real]
  conv_rhs => rw [pow_two, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  push_cast
  rw [show (0 : ℝ)^2 = 0 by norm_num, sub_zero, abs_of_nonneg (sq_nonneg _)]
  ring

theorem weight_zero_bound (r : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) :
    num r 0 θ / den r 0 ≤ 4 := by
  have heq : num r 0 θ / den r 0 =
      ∏ k ∈ range r, (θ+((k : ℝ)+1)^2)/((k : ℝ)+1)^2 := by
    unfold num den
    have hn := prod_erase_middle (fun k => θ + (k : ℝ)^2) 0 r
    have hd := prod_erase_middle (fun k => |(k : ℝ)^2 - (0 : ℝ)^2|) 0 r
    simp only [zero_add, prod_range_zero, one_mul] at hn hd
    rw [Nat.cast_zero, hn, hd, prod_div_real]
    congr 1
    · exact prod_congr rfl (fun k _ => by push_cast; ring)
    · exact prod_congr rfl (fun k _ => by push_cast; rw [show (0 : ℝ)^2 = 0 by norm_num, sub_zero, abs_of_nonneg (sq_nonneg _)]; ring)
  rw [heq]
  cases r with
  | zero => norm_num
  | succ n =>
    apply (zero_factor_prod_bound θ hθ0 hθ n).trans
    apply (div_le_iff₀ (by positivity)).2
    linarith

private theorem num_mul (r j : ℕ) (hj : j ≤ r) (θ : ℝ) :
    num r j θ * (θ+(j : ℝ)^2) = num r 0 θ * θ := by
  unfold num
  rw [prod_erase_mul _ _ (mem_range.mpr (by omega : j < r+1))]
  have hz := prod_erase_mul (range (r+1)) (fun k : ℕ => θ+(k : ℝ)^2)
    (mem_range.mpr (by omega : 0 < r+1))
  have hv : θ + ((0 : ℕ) : ℝ)^2 = θ := by norm_num
  rw [hv] at hz
  exact hz.symm

theorem weight_pos_bound (r j : ℕ) (hj : 0 < j) (hjr : j ≤ r) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) :
    num r j θ / den r j ≤ 8 / (j : ℝ)^2 := by
  have hden : den r 0 ≤ 2 * den r j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjr
    rw [den_zero, den]
    exact factorial_sq_le_two_mul_denominator j n hj
  have h0 : 0 < den r 0 := by rw [den_zero]; positivity
  have hd : 0 < den r j := by linarith
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj2 : 0 < (j : ℝ)^2 := by positivity
  have ht : 0 < θ+(j : ℝ)^2 := by positivity
  have hx := num_mul r j hjr θ
  have hb0 := (div_le_iff₀ h0).1 (weight_zero_bound r θ hθ0 hθ)
  have hn0 := num_nonneg r 0 θ hθ0
  have hnj := num_nonneg r j θ hθ0
  apply (div_le_div_iff₀ hd hj2).2
  calc
    _ ≤ num r j θ * (θ+(j : ℝ)^2) := mul_le_mul_of_nonneg_left (by linarith) hnj
    _ = num r 0 θ * θ := hx
    _ ≤ num r 0 θ := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hθ)]
    _ ≤ 4 * den r 0 := hb0
    _ ≤ _ := by linarith

theorem sum_inv_sq_le_two (r : ℕ) :
    (∑ k ∈ range r, (((k : ℝ)+1)^2)⁻¹) ≤ 2 := by
  cases r with
  | zero => norm_num
  | succ n =>
    apply (sum_inverse_square_cap n).trans
    exact sub_le_self _ (by positivity)

end SqrtDiffusion.Predictor.SquareSpaced
