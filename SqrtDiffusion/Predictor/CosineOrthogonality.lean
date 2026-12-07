import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators

namespace SqrtDiffusion.Predictor

/-- Endpoint half-weights for the `N+1` Lobatto sample locations. -/
def lobattoSampleWeight (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j = 0 ∨ j = Fin.last N then 1 / 2 else 1

/-- The endpoint mode factor in DCT-I. Kept distinct from sample weights. -/
def lobattoModeWeight (N : ℕ) (r : Fin (N + 1)) : ℝ :=
  if r = 0 ∨ r = Fin.last N then 1 / 2 else 1

private theorem sample_weight_formula {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    lobattoSampleWeight N j = 1 - (if j = 0 then 1 / 2 else 0) -
      (if j = Fin.last N then 1 / 2 else 0) := by
  have hn : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  by_cases hj : j = 0 <;> by_cases hk : j = Fin.last N <;>
    simp_all [lobattoSampleWeight] <;> norm_num

/-- Endpoint-weighted sums are the trapezoidal sums with their endpoints halved. -/
theorem sum_lobattoSampleWeight_mul {N : ℕ} (hN : 0 < N)
    (f : Fin (N + 1) → ℝ) :
    ∑ j, lobattoSampleWeight N j * f j =
      (∑ j, f j) - (f 0 + f (Fin.last N)) / 2 := by
  simp_rw [sample_weight_formula hN, sub_mul, one_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul]
  simp
  ring

@[simp]
theorem sum_lobattoSampleWeight {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin (N + 1), lobattoSampleWeight N j = N := by
  simpa using sum_lobattoSampleWeight_mul hN (fun _ => 1)

private theorem sine_mul_trapezoidal_cosine (N : ℕ) (a : ℝ) :
    2 * Real.sin (a / 2) *
      ((∑ j ∈ Finset.range (N + 1), Real.cos (a * j)) -
        (1 + Real.cos (a * N)) / 2) =
      Real.sin (N * a) * Real.cos (a / 2) := by
  have hsum := Real.sin_mul_sum_cos N a 0
  simp only [add_zero] at hsum
  have htrig := Real.two_mul_sin_mul_cos (N * a / 2) ((N - 1) * a / 2)
  have harg1 : N * a / 2 - (N - 1) * a / 2 = a / 2 := by ring
  have harg2 : N * a / 2 + (N - 1) * a / 2 = N * a - a / 2 := by ring
  rw [harg1, harg2, Real.sin_sub] at htrig
  rw [Finset.sum_range_succ]
  rw [mul_comm a (N : ℝ)]
  nlinarith [htrig]

/-- Nonzero cosine frequencies strictly below `2N` have zero endpoint-weighted sum. -/
theorem sum_lobatto_cosine_eq_zero {N k : ℕ} (hN : 0 < N)
    (hk : 0 < k) (hkN : k < 2 * N) :
    ∑ j : Fin (N + 1), lobattoSampleWeight N j *
      Real.cos ((k : ℝ) * j * Real.pi / N) = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hkNr : (k : ℝ) < 2 * N := by exact_mod_cast hkN
  have ha : 0 < ((k : ℝ) * Real.pi / N) / 2 := by positivity
  have hb : ((k : ℝ) * Real.pi / N) / 2 < Real.pi := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (div_lt_iff₀ hNr).mpr
    nlinarith [Real.pi_pos]
  have hs : Real.sin (((k : ℝ) * Real.pi / N) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha hb)
  have harg : (N : ℝ) * ((k : ℝ) * Real.pi / N) = k * Real.pi := by
    field_simp
  have ht := sine_mul_trapezoidal_cosine N ((k : ℝ) * Real.pi / N)
  rw [harg, Real.sin_nat_mul_pi, zero_mul] at ht
  have hzero := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) hs)
  rw [sum_lobattoSampleWeight_mul hN]
  convert hzero using 1
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
    Fin.val_last]
  congr 1
  · exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos ((k : ℝ) * j * Real.pi / N))
      (N + 1)).trans (Finset.sum_congr rfl fun j _ => by congr 1; ring)
  · congr 3
    ring


/-- The cosine table used by DCT-I (before reflecting the ordered nodes). -/
def lobattoCosine (N : ℕ) (r j : Fin (N + 1)) : ℝ :=
  Real.cos ((r : ℝ) * j * Real.pi / N)

private theorem sum_lobatto_cosine_zero {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin (N + 1), lobattoSampleWeight N j *
      Real.cos ((0 : ℝ) * j * Real.pi / N) = N := by
  simpa using sum_lobattoSampleWeight hN

private theorem sum_lobatto_cosine_double {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin (N + 1), lobattoSampleWeight N j *
      Real.cos (((2 * N : ℕ) : ℝ) * j * Real.pi / N) = N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have harg (j : Fin (N + 1)) :
      (((2 * N : ℕ) : ℝ) * j * Real.pi / N) = (j : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
  simp_rw [harg, Real.cos_nat_mul_two_pi, mul_one]
  exact sum_lobattoSampleWeight hN

private theorem sum_cosine_product_of_le {N : ℕ} (hN : 0 < N)
    (r s : Fin (N + 1)) (hrs : r ≤ s) :
    ∑ j, lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j =
      if r = s then (if r = 0 ∨ r = Fin.last N then (N : ℝ) else N / 2) else 0 := by
  have hprod (j : Fin (N + 1)) :
      2 * (lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j) =
      lobattoSampleWeight N j *
        Real.cos (((s.val - r.val : ℕ) : ℝ) * j * Real.pi / N) +
      lobattoSampleWeight N j *
        Real.cos (((r.val + s.val : ℕ) : ℝ) * j * Real.pi / N) := by
    have h := Real.two_mul_cos_mul_cos
      ((s : ℝ) * j * Real.pi / N) ((r : ℝ) * j * Real.pi / N)
    rw [show (s : ℝ) * j * Real.pi / N - (r : ℝ) * j * Real.pi / N =
      (((s.val - r.val : ℕ) : ℝ) * j * Real.pi / N) by rw [Nat.cast_sub hrs]; ring,
      show (s : ℝ) * j * Real.pi / N + (r : ℝ) * j * Real.pi / N =
      (((r.val + s.val : ℕ) : ℝ) * j * Real.pi / N) by push_cast; ring] at h
    dsimp [lobattoCosine]
    linear_combination lobattoSampleWeight N j * h
  have hsum :
      2 * (∑ j, lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j) =
      (∑ j : Fin (N + 1), lobattoSampleWeight N j *
        Real.cos (((s.val - r.val : ℕ) : ℝ) * j * Real.pi / N)) +
      (∑ j : Fin (N + 1), lobattoSampleWeight N j *
        Real.cos (((r.val + s.val : ℕ) : ℝ) * j * Real.pi / N)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hprod j
  by_cases heq : r = s
  · subst s
    simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero] at hsum ⊢
    rw [sum_lobatto_cosine_zero hN] at hsum
    by_cases hr0 : r = 0
    · subst r
      simp only [Fin.val_zero, zero_add, Nat.cast_zero] at hsum
      rw [sum_lobatto_cosine_zero hN] at hsum
      simp only [true_or, ↓reduceIte]
      linarith
    · by_cases hrN : r = Fin.last N
      · subst r
        simp only [Fin.val_last, ← two_mul] at hsum
        rw [sum_lobatto_cosine_double hN] at hsum
        simp only [or_true, ↓reduceIte]
        linarith
      · have hpos : 0 < r.val + r.val := by
          have : r.val ≠ 0 := by simpa using hr0
          omega
        have hlt : r.val + r.val < 2 * N := by
          have : r.val ≠ N := by simpa [Fin.ext_iff] using hrN
          omega
        rw [sum_lobatto_cosine_eq_zero hN hpos hlt] at hsum
        simp only [hr0, hrN, or_self, ↓reduceIte]
        linarith
  · have hdiff : 0 < s.val - r.val := by
      have : r.val ≠ s.val := by simpa [Fin.ext_iff] using heq
      omega
    have hdiff_lt : s.val - r.val < 2 * N := by omega
    have hsum_pos : 0 < r.val + s.val := by omega
    have hsum_lt : r.val + s.val < 2 * N := by
      have : r.val ≠ s.val := by simpa [Fin.ext_iff] using heq
      omega
    rw [sum_lobatto_cosine_eq_zero hN hdiff hdiff_lt,
      sum_lobatto_cosine_eq_zero hN hsum_pos hsum_lt] at hsum
    simp only [heq, ↓reduceIte]
    linarith

/-- The finite cosine table is orthogonal with the endpoint half-weights. -/
theorem sum_lobattoCosine_mul {N : ℕ} (hN : 0 < N) (r s : Fin (N + 1)) :
    ∑ j, lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j =
      if r = s then (if r = 0 ∨ r = Fin.last N then (N : ℝ) else N / 2) else 0 := by
  rcases le_total r s with hrs | hsr
  · exact sum_cosine_product_of_le hN r s hrs
  · have h := sum_cosine_product_of_le hN s r hsr
    by_cases heq : r = s
    · subst s
      exact h
    · simp only [Ne.symm heq, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Normalized DCT-I orthogonality, including both exceptional endpoint modes. -/
theorem lobattoCosine_orthogonality {N : ℕ} (hN : 0 < N) (r s : Fin (N + 1)) :
    (2 / N * lobattoModeWeight N r) *
      (∑ j, lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j) =
      if r = s then 1 else 0 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [sum_lobattoCosine_mul hN]
  by_cases h : r = s
  · simp only [h, ↓reduceIte]
    dsimp [lobattoModeWeight]
    split_ifs <;> field_simp
  · simp [h]

end SqrtDiffusion.Predictor
