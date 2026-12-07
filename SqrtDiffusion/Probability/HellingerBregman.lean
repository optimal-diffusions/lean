import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Bregman estimates for adaptive Hellinger comparison

These are the scalar identities in the proof of `lem:hellinger-chain` in the
exact manuscript snapshot. They do not assert a sequential experiment theorem.
-/

namespace SqrtDiffusion.Probability

/-- The triangular-discrimination generator used in the adaptive comparison. -/
noncomputable def triangularDiscrim (θ : ℝ) : ℝ := (θ - 1) ^ 2 / (θ + 1)

/-- Its derivative away from the pole at -1. -/
noncomputable def triangularDiscrimDeriv (θ : ℝ) : ℝ := 1 - 4 / (θ + 1) ^ 2

theorem hasDerivAt_triangularDiscrim (θ : ℝ) (hθ : 0 ≤ θ) :
    HasDerivAt triangularDiscrim (triangularDiscrimDeriv θ) θ := by
  have hne : θ + 1 ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 θ :=
    HasDerivAt.sub_const 1 (hasDerivAt_id θ)
  have hadd : HasDerivAt (fun x : ℝ => x + 1) 1 θ :=
    HasDerivAt.add_const 1 (hasDerivAt_id θ)
  have h := HasDerivAt.div (HasDerivAt.pow hsub 2) hadd hne
  convert h using 1
  · rfl
  · dsimp [triangularDiscrimDeriv]
    field_simp
    ring

@[simp]
theorem triangularDiscrim_one : triangularDiscrim 1 = 0 := by
  norm_num [triangularDiscrim]

theorem triangularDiscrim_nonneg (θ : ℝ) (hθ : 0 ≤ θ) :
    0 ≤ triangularDiscrim θ := by
  unfold triangularDiscrim
  positivity

theorem triangularDiscrim_le_add_one (θ : ℝ) (hθ : 0 ≤ θ) :
    triangularDiscrim θ ≤ θ + 1 := by
  unfold triangularDiscrim
  apply (div_le_iff₀ (by linarith : 0 < θ + 1)).2
  nlinarith

theorem sqrt_sub_one_sq_le_triangularDiscrim (θ : ℝ) (hθ : 0 ≤ θ) :
    (Real.sqrt θ - 1) ^ 2 ≤ triangularDiscrim θ := by
  unfold triangularDiscrim
  apply (le_div_iff₀ (by linarith : 0 < θ + 1)).2
  have hs := Real.sq_sqrt hθ
  have hp := mul_nonneg (Real.sqrt_nonneg θ) (sq_nonneg (Real.sqrt θ - 1))
  nlinarith

theorem triangularDiscrim_bregman_eq (θ t : ℝ) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    triangularDiscrim (θ * t) - triangularDiscrim θ -
        θ * triangularDiscrimDeriv θ * (t - 1) =
      4 * θ ^ 2 * (t - 1) ^ 2 / ((1 + θ) ^ 2 * (1 + θ * t)) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have h1θ : 1 + θ ≠ 0 := by linarith
  have hθt : θ * t + 1 ≠ 0 := by positivity
  have h1θt : 1 + θ * t ≠ 0 := by positivity
  unfold triangularDiscrim triangularDiscrimDeriv
  field_simp
  ring

theorem triangularDiscrim_bregman_le (θ t : ℝ) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    triangularDiscrim (θ * t) - triangularDiscrim θ -
        θ * triangularDiscrimDeriv θ * (t - 1) ≤
      4 * (Real.sqrt t - 1) ^ 2 := by
  rw [triangularDiscrim_bregman_eq θ t hθ ht]
  have hs := Real.sq_sqrt ht
  have hbound : θ ^ 2 * (Real.sqrt t + 1) ^ 2 ≤
      (1 + θ) ^ 2 * (1 + θ * t) := by
    have hprod := mul_nonneg hθ (sq_nonneg (θ * Real.sqrt t - 1))
    have hpos : 0 ≤ (1 + θ) * (1 + θ * (Real.sqrt t) ^ 2) := by positivity
    have hpoly : θ ^ 2 * (Real.sqrt t + 1) ^ 2 ≤
        (1 + θ) ^ 2 * (1 + θ * (Real.sqrt t) ^ 2) := by
      nlinarith only [hprod, hpos]
    simpa only [hs] using hpoly
  have hfactor : (t - 1) ^ 2 = (Real.sqrt t - 1) ^ 2 * (Real.sqrt t + 1) ^ 2 := by
    have hlinear : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by nlinarith only [hs]
    rw [hlinear, mul_pow]
  have hden : 0 < (1 + θ) ^ 2 * (1 + θ * t) := by positivity
  apply (div_le_iff₀ hden).2
  rw [hfactor]
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 4 * (Real.sqrt t - 1) ^ 2)
  nlinarith only [hmul]

end SqrtDiffusion.Probability
