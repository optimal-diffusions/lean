import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Pointwise foundations for complex posterior interpolation

These finite-family inequalities are independent of the existence of a posterior
kernel. In particular, complex exponentials below are not probability densities.
The zero filler in Jensen's inequality preserves constants independent of the
number of coefficients.
-/

namespace SqrtDiffusion.Posterior

open scoped BigOperators

variable {ι : Type*}

/-- Jensen with the unused weight assigned to the point zero. -/
theorem exp_weighted_sum_le (s : Finset ι) (α ℓ : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hcap : ∑ i ∈ s, α i ≤ 1) :
    Real.exp (∑ i ∈ s, α i * ℓ i) ≤
      1 - ∑ i ∈ s, α i + ∑ i ∈ s, α i * Real.exp (ℓ i) := by
  have h := convexOn_exp.map_add_sum_le (t := s) (w := α) (p := ℓ)
    (v := 1 - ∑ i ∈ s, α i) (q := 0) hα (by ring)
    (fun _ _ => Set.mem_univ _) (by linarith) (Set.mem_univ _)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h

/-- The real-part bound on the unnormalized complex likelihood. -/
theorem complex_exp_sum_norm_le (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hcap : ∑ i ∈ s, (σ i).re ≤ 1) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ))‖ ≤
      1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (ℓ i) := by
  rw [Complex.norm_exp]
  simpa using exp_weighted_sum_le s (fun i => (σ i).re) ℓ hre hcap

/-- Doubling the real weights gives the squared-norm domination needed for L². -/
theorem complex_exp_sum_norm_sq_le (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re) (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ))‖ ^ 2 ≤
      1 - 2 * ∑ i ∈ s, (σ i).re +
        2 * ∑ i ∈ s, (σ i).re * Real.exp (ℓ i) := by
  rw [Complex.norm_exp, pow_two, ← Real.exp_add]
  have h := exp_weighted_sum_le s (fun i => 2 * (σ i).re) ℓ
    (fun i hi => mul_nonneg (by norm_num) (hre i hi))
    (by simpa only [← Finset.mul_sum] using hcap)
  simpa [Complex.mul_re, Finset.mul_sum, Finset.sum_add_distrib, mul_add,
    ← two_mul, mul_assoc] using h

/-- An explicit sector constant avoids a hidden dependence on family size. -/
theorem norm_le_sector {z : ℂ} {K : ℝ} (hre : 0 ≤ z.re)
    (him : |z.im| ≤ K * z.re) : ‖z‖ ≤ (1 + K) * z.re := by
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ z.re + K * z.re := by rw [abs_of_nonneg hre]; gcongr
    _ = (1 + K) * z.re := by ring

/-- Sector control of the full log-likelihood exponent, before exponentiating. -/
theorem norm_sum_mul_real_le (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ) (K : ℝ)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re) :
    ‖∑ i ∈ s, σ i * (ℓ i : ℂ)‖ ≤
      (1 + K) * ∑ i ∈ s, (σ i).re * |ℓ i| := by
  calc
    ‖∑ i ∈ s, σ i * (ℓ i : ℂ)‖ ≤ ∑ i ∈ s, ‖σ i * (ℓ i : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ((1 + K) * (σ i).re) * |ℓ i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_le_sector (hre i hi) (him i hi))
        (abs_nonneg _)
    _ = (1 + K) * ∑ i ∈ s, (σ i).re * |ℓ i| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Both interpolation remainders have quadratic control on the unit disk. -/
theorem complex_exp_remainders_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1 - z‖ + ‖Complex.exp z - 1‖ ^ 2 ≤ 5 * ‖z‖ ^ 2 := by
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hz
  have h₂ := Complex.norm_exp_sub_one_le hz
  have hsq : ‖Complex.exp z - 1‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  nlinarith

/-- Weighted Cauchy--Schwarz, with no strict positivity requirement on weights. -/
theorem weighted_abs_sum_sq_le (s : Finset ι) (α ℓ : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) :
    (∑ i ∈ s, α i * |ℓ i|) ^ 2 ≤
      (∑ i ∈ s, α i) * ∑ i ∈ s, α i * (ℓ i) ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hα
    (fun i hi => mul_nonneg (hα i hi) (sq_nonneg _))
  intro i hi
  simp only [mul_pow, sq_abs]
  ring_nf
  exact le_rfl

/-- A uniform scalar lower bound for the exponential remainder on the unit interval. -/
theorem sq_le_four_exp_remainder {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 ≤ 4 * (Real.exp x - 1 - x) := by
  have h := Real.exp_bound (n := 3) hx (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have hcube : |x| ^ 3 ≤ x ^ 2 := by
    calc
      |x| ^ 3 = |x| ^ 2 * |x| := by ring
      _ ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = x ^ 2 := by simp
  have hlower := (abs_le.mp h).1
  nlinarith

/-- Scalar coercivity valid for arbitrarily large log likelihoods of either sign. -/
theorem min_sq_abs_le_four_exp_remainder (x : ℝ) :
    min (x ^ 2) |x| ≤ 4 * (Real.exp x - 1 - x) := by
  by_cases hsmall : |x| ≤ 1
  · exact (min_le_left _ _).trans (sq_le_four_exp_remainder hsmall)
  by_cases hpos : 0 ≤ x
  · have h := Real.quadratic_le_exp_of_nonneg hpos
    have hrem : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
    exact (min_le_left _ _).trans (by nlinarith)
  have hx : x < -1 := by
    rw [abs_of_neg (lt_of_not_ge hpos)] at hsmall
    linarith
  have hr : 0 < |x| := abs_pos.mpr (by linarith)
  have hw : |x|⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr (by linarith)
  have h := exp_weighted_sum_le ({()} : Finset Unit) (fun _ => |x|⁻¹)
    (fun _ => x) (by intro i hi; exact inv_nonneg.mpr hr.le) (by simpa using hw)
  simp only [Finset.sum_singleton] at h
  have hprod : |x|⁻¹ * x = -1 := by
    rw [abs_of_neg (by linarith : x < 0)]
    field_simp [ne_of_lt (by linarith : x < 0)]
  rw [hprod] at h
  have hscaled := mul_le_mul_of_nonneg_left h hr.le
  have hlow := sq_le_four_exp_remainder (x := -1) (by norm_num)
  norm_num at hlow
  have habs : |x| = -x := abs_of_neg (by linarith)
  have hinv : |x| * |x|⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
  have hid : |x| * (1 - |x|⁻¹ + |x|⁻¹ * Real.exp x) =
      |x| - 1 + Real.exp x := by
    calc
      _ = |x| - |x| * |x|⁻¹ + (|x| * |x|⁻¹) * Real.exp x := by ring
      _ = _ := by rw [hinv]; ring
  rw [hid] at hscaled
  apply (min_le_right _ _).trans
  nlinarith

/-- This inequality is convenient for the large weighted-log branch. -/
theorem abs_le_one_add_four_exp_remainder (x : ℝ) :
    |x| ≤ 1 + 4 * (Real.exp x - 1 - x) := by
  have hrem : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  by_cases hx : |x| ≤ 1
  · linarith
  have hsq : |x| ≤ x ^ 2 := by
    nlinarith [sq_abs x]
  have h := min_sq_abs_le_four_exp_remainder x
  rw [min_eq_right hsq] at h
  linarith

/-- A weighted quadratic is controlled even if its individual argument is large. -/
theorem weighted_sq_le_four_exp_remainder {a x : ℝ}
    (ha₁ : a ≤ 1) (hax : a * |x| ≤ 1) :
    a * x ^ 2 ≤ 4 * (Real.exp x - 1 - x) := by
  have h₁ : a * x ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have h₂ : a * x ^ 2 ≤ |x| := by
    have h := mul_le_mul_of_nonneg_right hax (abs_nonneg x)
    simpa only [mul_assoc, ← sq, sq_abs, one_mul] using h
  exact (le_min h₁ h₂).trans (min_sq_abs_le_four_exp_remainder x)

/-- Explicit Taylor control on an arbitrary fixed ball, rather than just the unit ball. -/
theorem complex_exp_remainders_le_on_ball {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp z - 1 - z‖ + ‖Complex.exp z - 1‖ ^ 2 ≤
      (Real.exp R + (Real.exp R) ^ 2) * ‖z‖ ^ 2 := by
  have h₁ := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  have h₂ := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  norm_num [Finset.sum_range_succ] at h₁ h₂
  have h₁' : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp R := by
    have heq : Complex.exp z - (1 + z) = Complex.exp z - 1 - z := by ring
    rw [heq] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (sq_nonneg _))
  have h₂' : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp R :=
    h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h₂' 2
  nlinarith

/-- Small weighted absolute sum: the exponential remainder bound with explicit sector constant. -/
theorem interpolation_remainders_small (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : ∑ i ∈ s, (σ i).re * |ℓ i| ≤ 1) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1 -
      ∑ i ∈ s, σ i * (ℓ i : ℂ)‖ +
      ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1‖ ^ 2 ≤
        (4 * (1 + K) ^ 2 * (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2)) *
          (∑ i ∈ s, (σ i).re) * ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
  have hnorm := norm_sum_mul_real_le s σ ℓ K hre him
  have hball : ‖∑ i ∈ s, σ i * (ℓ i : ℂ)‖ ≤ 1 + K := by
    exact hnorm.trans (by nlinarith)
  have hbase := complex_exp_remainders_le_on_ball hball
  have hcauchy := weighted_abs_sum_sq_le s (fun i => (σ i).re) ℓ hre
  have hquad : ∑ i ∈ s, (σ i).re * (ℓ i) ^ 2 ≤
      4 * ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hα := Finset.single_le_sum hre hi
    have hαℓ := Finset.single_le_sum
      (fun j hj => mul_nonneg (hre j hj) (abs_nonneg (ℓ j))) hi
    exact weighted_sq_le_four_exp_remainder (hα.trans hcap)
      (hαℓ.trans hsmall)
  have hbar : 0 ≤ ∑ i ∈ s, (σ i).re := Finset.sum_nonneg hre
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hCS : (∑ i ∈ s, (σ i).re * |ℓ i|) ^ 2 ≤
      (∑ i ∈ s, (σ i).re) * (4 * ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i)) :=
    hcauchy.trans (mul_le_mul_of_nonneg_left hquad hbar)
  calc
    _ ≤ (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2) *
        ‖∑ i ∈ s, σ i * (ℓ i : ℂ)‖ ^ 2 := hbase
    _ ≤ (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2) *
        ((1 + K) * ∑ i ∈ s, (σ i).re * |ℓ i|) ^ 2 := by gcongr
    _ = ((1 + K) ^ 2 * (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2)) *
        (∑ i ∈ s, (σ i).re * |ℓ i|) ^ 2 := by ring
    _ ≤ ((1 + K) ^ 2 * (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2)) *
        ((∑ i ∈ s, (σ i).re) *
          (4 * ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i))) := by
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = _ := by ring

/-- A weighted absolute sum above one is controlled by weighted exponential remainders. -/
theorem weighted_abs_sum_le_eight_remainder (s : Finset ι) (α ℓ : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hcap : ∑ i ∈ s, α i ≤ 1 / 2)
    (hlarge : 1 < ∑ i ∈ s, α i * |ℓ i|) :
    ∑ i ∈ s, α i * |ℓ i| ≤ 8 * ∑ i ∈ s, α i * (Real.exp (ℓ i) - 1 - ℓ i) := by
  have h := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (abs_le_one_add_four_exp_remainder (ℓ i)) (hα i hi))
  have hsum : ∑ i ∈ s, α i * (1 + 4 * (Real.exp (ℓ i) - 1 - ℓ i)) =
      (∑ i ∈ s, α i) + 4 * ∑ i ∈ s, α i * (Real.exp (ℓ i) - 1 - ℓ i) := by
    simp_rw [mul_add, mul_one, ← mul_assoc, mul_comm (α _) 4]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hsum] at h
  linarith

/-- Jensen at the positive parts supplies the exponential estimate in the large branch. -/
theorem exp_two_weighted_pos_le (s : Finset ι) (α ℓ : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hcap : 2 * ∑ i ∈ s, α i ≤ 1) :
    Real.exp (2 * ∑ i ∈ s, α i * max (ℓ i) 0) ≤
      1 + 2 * ∑ i ∈ s, α i * max (ℓ i) 0 +
        2 * ∑ i ∈ s, α i * (Real.exp (ℓ i) - 1 - ℓ i) := by
  have h := exp_weighted_sum_le s (fun i => 2 * α i) (fun i => max (ℓ i) 0)
    (fun i hi => mul_nonneg (by norm_num) (hα i hi))
    (by simpa only [← Finset.mul_sum] using hcap)
  simp_rw [mul_assoc, ← Finset.mul_sum] at h
  have hpoint (i : ι) : Real.exp (max (ℓ i) 0) ≤
      1 + max (ℓ i) 0 + (Real.exp (ℓ i) - 1 - ℓ i) := by
    by_cases hi : 0 ≤ ℓ i
    · rw [max_eq_left hi]; linarith
    · rw [max_eq_right (le_of_not_ge hi), Real.exp_zero]
      linarith [Real.add_one_le_exp (ℓ i)]
  have hsum := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hpoint i) (hα i hi))
  have hid : ∑ i ∈ s, α i *
      (1 + max (ℓ i) 0 + (Real.exp (ℓ i) - 1 - ℓ i)) =
        (∑ i ∈ s, α i) + (∑ i ∈ s, α i * max (ℓ i) 0) +
          ∑ i ∈ s, α i * (Real.exp (ℓ i) - 1 - ℓ i) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hid] at hsum
  linarith

/-- The large weighted-log branch of the pointwise interpolation remainder estimate. -/
theorem interpolation_remainders_large (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hlarge : 1 < ∑ i ∈ s, (σ i).re * |ℓ i|) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1 -
      ∑ i ∈ s, σ i * (ℓ i : ℂ)‖ +
      ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1‖ ^ 2 ≤
        (118 + 8 * K) * (∑ i ∈ s, (σ i).re) *
          ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
  let z : ℂ := ∑ i ∈ s, σ i * (ℓ i : ℂ)
  let S : ℝ := ∑ i ∈ s, (σ i).re * |ℓ i|
  let P : ℝ := ∑ i ∈ s, (σ i).re * max (ℓ i) 0
  let R : ℝ := ∑ i ∈ s, (σ i).re * (Real.exp (ℓ i) - 1 - ℓ i)
  have hz : ‖z‖ ≤ (1 + K) * S := norm_sum_mul_real_le s σ ℓ K hre him
  have hreP : z.re ≤ P := by
    simp only [z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, P]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (le_max_left (ℓ i) 0) (hre i hi))
  have hPS : P ≤ S := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hre i hi)
  have hA : ‖Complex.exp z‖ ≤ Real.exp P := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hreP
  have hAsq : ‖Complex.exp z‖ ^ 2 ≤ Real.exp (2 * P) := by
    calc
      _ ≤ (Real.exp P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
      _ = Real.exp (2 * P) := by rw [pow_two, ← Real.exp_add, ← two_mul]
  have hExp : Real.exp (2 * P) ≤ 1 + 2 * S + 2 * R :=
    (exp_two_weighted_pos_le s (fun i => (σ i).re) ℓ hre hcap).trans (by linarith)
  have hSR : S ≤ 8 * R := weighted_abs_sum_le_eight_remainder s
    (fun i => (σ i).re) ℓ hre (by linarith) hlarge
  have hdiff : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + 1 := by
    simpa using norm_sub_le (Complex.exp z) (1 : ℂ)
  have hlin : ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp z‖ + 1 + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add hdiff le_rfl)
  have hdiffsq : ‖Complex.exp z - 1‖ ^ 2 ≤ 2 * ‖Complex.exp z‖ ^ 2 + 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith [sq_nonneg (‖Complex.exp z‖ - 1)]
  have hAnorm : ‖Complex.exp z‖ ≤ ‖Complex.exp z‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖Complex.exp z‖ - 1 / 2)]
  have hbound : ‖Complex.exp z - 1 - z‖ + ‖Complex.exp z - 1‖ ^ 2 ≤
      (118 + 8 * K) * R := by
    have hSlarge : 1 < S := hlarge
    have hRA : ‖Complex.exp z‖ ^ 2 ≤ 1 + 2 * S + 2 * R := hAsq.trans hExp
    have hscaled := mul_le_mul_of_nonneg_left hSR (by linarith : 0 ≤ 14 + K)
    nlinarith
  have hweights : R ≤ (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hrem : 0 ≤ Real.exp (ℓ i) - 1 - ℓ i := by
      linarith [Real.add_one_le_exp (ℓ i)]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hre hi) hrem
  exact hbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hweights
      (by linarith : 0 ≤ 118 + 8 * K))

/-- The small-exponent part of the interpolation remainder argument.

The bound keeps the weighted quadratic quantity explicit, so it applies even
when individual log likelihoods are large. Converting that quantity to the
sum of exponential remainders is a separate scalar estimate.
-/
theorem interpolation_remainders_le_weighted_sq (s : Finset ι)
    (σ : ι → ℂ) (ℓ : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hsmall : (1 + K) * ∑ i ∈ s, (σ i).re * |ℓ i| ≤ 1) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1 -
      ∑ i ∈ s, σ i * (ℓ i : ℂ)‖ +
      ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1‖ ^ 2 ≤
        5 * (1 + K) ^ 2 * (∑ i ∈ s, (σ i).re) *
          ∑ i ∈ s, (σ i).re * (ℓ i) ^ 2 := by
  have hnorm := norm_sum_mul_real_le s σ ℓ K hre him
  have hbase := complex_exp_remainders_le (hnorm.trans hsmall)
  have hS : 0 ≤ ∑ i ∈ s, (σ i).re * |ℓ i| :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hre i hi) (abs_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcauchy := weighted_abs_sum_sq_le s (fun i => (σ i).re) ℓ hre
  calc
    _ ≤ 5 * ‖∑ i ∈ s, σ i * (ℓ i : ℂ)‖ ^ 2 := hbase
    _ ≤ 5 * ((1 + K) * ∑ i ∈ s, (σ i).re * |ℓ i|) ^ 2 := by gcongr
    _ = (5 * (1 + K) ^ 2) * (∑ i ∈ s, (σ i).re * |ℓ i|) ^ 2 := by ring
    _ ≤ (5 * (1 + K) ^ 2) *
        ((∑ i ∈ s, (σ i).re) * ∑ i ∈ s, (σ i).re * (ℓ i) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ = _ := by ring

/-- A degree-independent, explicit constant for the full pointwise remainder bound. -/
noncomputable def interpolationRemainderConstant (K : ℝ) : ℝ :=
  4 * (1 + K) ^ 2 * (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2) + 118 + 8 * K

/-- The complete pointwise inequality underlying `eq:interpolation-remainders`.

This does not assume that the inputs are log likelihood ratios; consequently it
is available before constructing the probabilistic interpolation interface.
The source's strict cap below one half implies the weaker cap used here.
-/
theorem interpolation_remainders (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1 -
      ∑ i ∈ s, σ i * (ℓ i : ℂ)‖ +
      ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) - 1‖ ^ 2 ≤
        interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) *
          ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
  have hbar : 0 ≤ ∑ i ∈ s, (σ i).re := Finset.sum_nonneg hre
  have hrem : 0 ≤ ∑ i ∈ s, (Real.exp (ℓ i) - 1 - ℓ i) := by
    apply Finset.sum_nonneg
    intro i hi
    linarith [Real.add_one_le_exp (ℓ i)]
  by_cases hsmall : ∑ i ∈ s, (σ i).re * |ℓ i| ≤ 1
  · have h := interpolation_remainders_small s σ ℓ K hK hre him (by linarith) hsmall
    apply h.trans
    have hC : 4 * (1 + K) ^ 2 * (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2) ≤
        interpolationRemainderConstant K := by
      unfold interpolationRemainderConstant
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hbar) hrem
  · have h := interpolation_remainders_large s σ ℓ K hK hre him hcap (lt_of_not_ge hsmall)
    apply h.trans
    have hC : 118 + 8 * K ≤ interpolationRemainderConstant K := by
      unfold interpolationRemainderConstant
      have hpos : 0 ≤ 4 * (1 + K) ^ 2 *
          (Real.exp (1 + K) + (Real.exp (1 + K)) ^ 2) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hbar) hrem

/-- Pointwise domination after an independently established normalizer bound. -/
theorem normalized_complex_exp_sum_norm_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → ℝ) (Z : ℂ) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (hcap : ∑ i ∈ s, (σ i).re ≤ 1) (hZ : 1 / 2 ≤ ‖Z‖) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) / Z‖ ≤
      2 * (1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (ℓ i)) := by
  have h := complex_exp_sum_norm_le s σ ℓ hre hcap
  have hnonneg := (norm_nonneg _).trans h
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖Z‖)).mpr
  nlinarith

/-- L² pointwise domination after an independently established normalizer bound. -/
theorem normalized_complex_exp_sum_norm_sq_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → ℝ) (Z : ℂ) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1) (hZ : 1 / 2 ≤ ‖Z‖) :
    ‖Complex.exp (∑ i ∈ s, σ i * (ℓ i : ℂ)) / Z‖ ^ 2 ≤
      4 * (1 - 2 * ∑ i ∈ s, (σ i).re +
        2 * ∑ i ∈ s, (σ i).re * Real.exp (ℓ i)) := by
  have h := complex_exp_sum_norm_sq_le s σ ℓ hre hcap
  have hnonneg := (sq_nonneg _).trans h
  have hZsq : 1 / 4 ≤ ‖Z‖ ^ 2 := by nlinarith [norm_nonneg Z]
  rw [norm_div, div_pow]
  apply (div_le_iff₀ (by positivity : 0 < ‖Z‖ ^ 2)).mpr
  nlinarith

end SqrtDiffusion.Posterior
