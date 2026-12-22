import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sharp factorial in the current manuscript's consistency argument.
Unlike a uniform mean-value bound, integration retains the (n+1)! divisor. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Two-sided vector Taylor remainder with the sharp factorial denominator. -/
theorem taylor_remainder_norm_sharp (f : ℝ → E) (n : ℕ) {s x C : ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc s x))
    (hC : ∀ y ∈ uIcc s x, ‖iteratedDerivWithin (n + 1) f (uIcc s x) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (uIcc s x) s x‖ ≤
      C * |x - s| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [taylor_integral_remainder hf]
  have hbound : IntervalIntegrable (fun t : ℝ => C / (n.factorial : ℝ) * |t-x|^n)
      volume s x := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hnorm : ∀ᵐ t ∂volume.restrict (uIoc s x),
      ‖((x-t)^n / (n.factorial : ℝ)) •
        iteratedDerivWithin (n+1) f (uIcc s x) t‖ ≤
          C / (n.factorial : ℝ) * |t-x|^n := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    calc
      _ ≤ |x-t|^n / (n.factorial : ℝ) * C :=
        mul_le_mul_of_nonneg_left (hC t (uIoc_subset_uIcc ht)) (by positivity)
      _ = _ := by rw [abs_sub_comm x t]; ring
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound.def' hnorm
  have hpow : (∫ t in uIoc s x, |t-x|^n) = |x-s|^(n+1) / (n+1) := by
    rw [uIoc_comm]
    simpa only [abs_sub_comm] using integral_pow_abs_sub_uIoc (a := x) (b := s) n
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (hmono.trans_eq ?_)
  rw [integral_const_mul, hpow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- The sharp bound with a fixed surrounding interval and arbitrary center. -/
theorem centered_taylor_remainder_sharp (f : ℝ → E) (n : ℕ) {a b s x C : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc a b))
    (hC : ∀ y ∈ Icc a b, ‖iteratedDerivWithin (n + 1) f (Icc a b) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Icc a b) s x‖ ≤
      C * |x - s| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases heq : s = x
  · subst x
    simp
  have hsub : uIcc s x ⊆ Icc a b := by
    intro y hy
    exact ⟨(le_min hs.1 hx.1).trans hy.1, hy.2.trans (max_le hs.2 hx.2)⟩
  have hrest (k : ℕ) (hk : k ≤ n+1) (y : ℝ) (hy : y ∈ uIcc s x) :
      iteratedDerivWithin k f (uIcc s x) y = iteratedDerivWithin k f (Icc a b) y := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc heq)
      (uniqueDiffOn_Icc hab) (hf.of_le (by exact_mod_cast hk)) hy]
  have hTaylor : taylorWithinEval f n (uIcc s x) s x =
      taylorWithinEval f n (Icc a b) s x := by
    rw [taylor_within_apply, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hrest k (by have := Finset.mem_range.1 hk; omega) s left_mem_uIcc]
  have hLocal : ∀ y ∈ uIcc s x,
      ‖iteratedDerivWithin (n+1) f (uIcc s x) y‖ ≤ C := by
    intro y hy
    rw [hrest (n+1) le_rfl y hy]
    exact hC y (hsub hy)
  simpa only [hTaylor] using taylor_remainder_norm_sharp f n (hf.mono hsub) hLocal

end SqrtDiffusion.CurrentUpper
