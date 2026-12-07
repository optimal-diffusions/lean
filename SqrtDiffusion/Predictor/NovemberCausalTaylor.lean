import SqrtDiffusion.Predictor.NovemberCausalSquareAdapter
import Mathlib.Analysis.Calculus.Taylor

/-!
A two-sided vector Taylor remainder for the causal stencil. The expansion
point is the left endpoint of the outgoing cell, not the left endpoint of
the backward stencil. Both sides use the same polynomial.
-/

open Set
open scoped BigOperators
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem centered_taylor_remainder
    (f : ℝ → E) (n : ℕ) {a b s x C : ℝ} (hab : a < b)
    (hs : s ∈ Icc a b) (hx : x ∈ Icc a b)
    (hf : ContDiffOn ℝ (n+1) f (Icc a b))
    (hD : ∀ y ∈ Icc a b, ‖iteratedDerivWithin (n+1) f (Icc a b) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Icc a b) s x‖ ≤
      ((n.factorial : ℝ)⁻¹ * |x-s|^(n+1))*C := by
  have hsub : uIcc s x ⊆ Icc a b := by
    intro y hy
    by_cases h : s ≤ x
    · rw [uIcc_of_le h] at hy
      exact ⟨hs.1.trans hy.1, hy.2.trans hx.2⟩
    · rw [uIcc_of_ge (le_of_not_ge h)] at hy
      exact ⟨hx.1.trans hy.1, hy.2.trans hs.2⟩
  have hd := hf.differentiableOn_iteratedDerivWithin
    (mod_cast n.lt_succ_self) (uniqueDiffOn_Icc hab)
  have hbase : ∀ y ∈ uIcc s x,
      HasDerivWithinAt (fun y => taylorWithinEval f n (Icc a b) y x)
        (((n.factorial : ℝ)⁻¹ * (x-y)^n) • iteratedDerivWithin (n+1) f (Icc a b) y)
        (uIcc s x) y := fun y hy =>
    (hasDerivWithinAt_taylorWithinEval_at_Icc x hab (hsub hy) hf.of_succ hd).mono hsub
  have hC : 0 ≤ C := (norm_nonneg _).trans (hD s hs)
  have hbound : ∀ y ∈ uIcc s x,
      ‖(((n.factorial : ℝ)⁻¹ * (x-y)^n) •
        iteratedDerivWithin (n+1) f (Icc a b) y)‖ ≤ ((n.factorial : ℝ)⁻¹ * |x-s|^n) * C := by
    intro y hy
    have hdist : |x-y| ≤ |x-s| := by
      by_cases h : s ≤ x
      · rw [uIcc_of_le h] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hy.1]
      · have h' := le_of_not_ge h
        rw [uIcc_of_ge h'] at hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy.1), abs_of_nonpos (sub_nonpos.mpr h')]
        linarith [hy.2]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
    gcongr
    exact hD y (hsub hy)
  have hbnd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hbase hbound (convex_uIcc s x) left_mem_uIcc right_mem_uIcc
  rw [taylorWithinEval_self, Real.norm_eq_abs] at hbnd
  refine hbnd.trans_eq ?_
  rw [pow_succ]
  ring

def normalizedTaylor (f : ℝ → E) (r : ℕ) (a b s h : ℝ) (j : Fin (r+1)) : E :=
  (((j.val.factorial : ℝ)⁻¹) * h^j.val) • iteratedDerivWithin j.val f (Icc a b) s

theorem normalizedTaylor_eval (f : ℝ → E) (r : ℕ) (a b s h θ : ℝ) :
    SqrtDiffusion.Predictor.vectorPolynomialEval (normalizedTaylor f r a b s h) θ =
      taylorWithinEval f r (Icc a b) s (s+h*θ) := by
  rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
  unfold SqrtDiffusion.Predictor.vectorPolynomialEval normalizedTaylor
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, show s+h*θ-s = h*θ by ring, mul_pow]
  congr 1
  ring

/-- Discharge the normalized polynomial-fit interface from Taylor regularity
and a uniform derivative/radius budget on the whole stencil window. -/
theorem normalizedTaylor_fit
    (f : ℝ → E) (r : ℕ) {a b s h C R ε : ℝ} (hab : a < b)
    (hs : s ∈ Icc a b) (hf : ContDiffOn ℝ (r+1) f (Icc a b))
    (hD : ∀ y ∈ Icc a b, ‖iteratedDerivWithin (r+1) f (Icc a b) y‖ ≤ C)
    (hwindow : ∀ θ ∈ Icc (-((r : ℝ)^2)) 1, s+h*θ ∈ Icc a b ∧ |s+h*θ-s| ≤ R)
    (hbudget : ((r.factorial : ℝ)⁻¹ * R^(r+1))*C ≤ ε) :
    ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
      ‖f (s+h*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval (normalizedTaylor f r a b s h) θ‖ ≤ ε := by
  intro θ hθ
  obtain ⟨hmem, hR⟩ := hwindow θ hθ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hD s hs)
  rw [normalizedTaylor_eval]
  refine (centered_taylor_remainder f r hab hs hmem hf hD).trans (?_ : _ ≤ _)
  refine le_trans ?_ hbudget
  gcongr

end SqrtDiffusion.Predictor.NovemberCausal
