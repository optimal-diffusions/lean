import SqrtDiffusion.Predictor.NovemberCausalTaylor
import SqrtDiffusion.Predictor.NovemberCausalWindow
import Mathlib.Tactic.FieldSimp

/-! Exponential Taylor approximation from the factorial derivative budget
in the physical dyadic window. The analytic derivative estimate is supplied
by the exact probability-flow regularity theorem, not inferred here. -/
open Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

/-- A factor-of-four margin pays the one-factorial loss in the vector
mean-value form of the Taylor estimate. -/
theorem factorial_taylor_budget (r : ℕ) {A R B : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B) (hsmall : R*B ≤ 1/4) :
    ((r.factorial : ℝ)⁻¹ * R^(r+1)) *
      (A * ((r+1).factorial : ℝ) * B^(r+1)) ≤ A * (1/2 : ℝ)^r := by
  have hf : (r.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero r)
  have hr : (r : ℝ)+1 ≤ (2 : ℝ)^r := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := r)))
  have hpow := pow_le_pow_left₀ (mul_nonneg hR hB) hsmall (r+1)
  have hnon : 0 ≤ ((r : ℝ)+1) := by positivity
  have hprod : ((r : ℝ)+1) * (R*B)^(r+1) ≤ (1/2 : ℝ)^r := by
    calc
      _ ≤ ((r : ℝ)+1) * (1/4 : ℝ)^(r+1) := mul_le_mul_of_nonneg_left hpow hnon
      _ ≤ (2 : ℝ)^r * (1/4 : ℝ)^(r+1) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (1/2 : ℝ)^r * (1/4) := by
        rw [pow_succ (1/4 : ℝ)]
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := by nlinarith [show 0 ≤ (1/2 : ℝ)^r by positivity]
  calc
    _ = A * (((r : ℝ)+1) * (R*B)^(r+1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      field_simp [hf]
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hA

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real-cell specialization of the source polynomial fit given the exact
flow derivative bound on the clipped Taylor window. The quantity `B` is
the upper bound for the local derivative multiplier, such as
`C/(τmin/2 + τ₀)` from the exact flow regularity bound. -/
theorem causal_cell_taylor_fit (f : ℝ → E)
    {H : ℝ} (hH : 0 < H) {m J r i : ℕ}
    (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m) (hi : m ≤ i) (hiN : i < (J+1)*m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfit : let s := elapsedTime H m J i
      let d := elapsedTime H m J (i+1)-s
      (r : ℝ)^2*d*B ≤ 1/4)
    (hreg : let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
      ContDiffOn ℝ (r+1) f (Icc (τmin/2) H))
    (hder : let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
      ∀ y ∈ Icc (τmin/2) H,
        ‖iteratedDerivWithin (r+1) f (Icc (τmin/2) H) y‖ ≤
          A * ((r+1).factorial : ℝ) * B^(r+1)) :
    let s := elapsedTime H m J i
    let d := elapsedTime H m J (i+1)-s
    let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
    ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
      ‖f (s+d*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval
          (normalizedTaylor f r (τmin/2) H s d) θ‖ ≤ A*(1/2 : ℝ)^r := by
  let s := elapsedTime H m J i
  let d := elapsedTime H m J (i+1)-s
  let τmin := timeUnit H m J * blockScale (i/m) * (m : ℝ)
  let R := (r : ℝ)^2*d
  have hd : 0 < d := sub_pos.mpr (elapsedTime_lt_succ hH hm J i)
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) hd.le
  have hw := (square_window_geometry hH hm hr0 hr hi hiN).2.2
  have hzero : (0:ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith [sq_nonneg (r:ℝ)], zero_le_one⟩
  have hOne : (1:ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith [sq_nonneg (r:ℝ)], le_rfl⟩
  have hsRaw : τmin/2 ≤ s + d * 0 := (hw 0 hzero).1
  have huRaw : s + d * 1 ≤ H := (hw 1 hOne).2.1
  have hAB : τmin/2 < H := by linarith
  have hs : s ∈ Icc (τmin/2) H := ⟨by linarith, by linarith⟩
  exact normalizedTaylor_fit f r hAB hs hreg hder
    (fun θ hθ => ⟨⟨(hw θ hθ).1,(hw θ hθ).2.1⟩,(hw θ hθ).2.2⟩)
    (factorial_taylor_budget r hA hR hB hfit)

end SqrtDiffusion.Predictor.NovemberCausal
