import SqrtDiffusion.Predictor.NovemberCausalMesh
import SqrtDiffusion.Predictor.SquareSpacedInterpolationFidelity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Current manuscript Appendix C: the square-spaced stencil and its stability.
The interpolation estimate uses the existing stronger constant 20 and
checks both comparisons with the manuscript's explicit numerical constant. -/

noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped BigOperators

/-- Numerical conclusion of `lem:square`, for the actual Lagrange weights. -/
theorem quadratic_lagrange_sum_le_23 (r : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ j : Fin (r + 1), |lagrangeWeight SquareSpaced.node j θ|) ≤ 23 := by
  exact (SquareSpaced.factor_le_twenty r θ hθ0 hθ1).trans (by norm_num)

/-- Both numerical comparisons for the explicit constant in `lem:square`. -/
theorem quadratic_lagrange_constant :
    20 ≤ Real.exp (Real.pi ^ 2 / 6) * (1 + Real.pi ^ 2 / 3) ∧
      Real.exp (Real.pi ^ 2 / 6) * (1 + Real.pi ^ 2 / 3) ≤ 23 := by
  have hp0 := Real.pi_pos
  have hplo := Real.pi_gt_d2
  have hphi := Real.pi_lt_d4
  have hexplo : (49 / 10 : ℝ) ≤ Real.exp (8 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) 6
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hexphi : Real.exp (33 / 40) ≤ (23 / 10 : ℝ) := by
    have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 33 / 40)
      (by norm_num : (33 / 40 : ℝ) ≤ 1) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    linarith
  have helo : (49 / 10 : ℝ) ≤ Real.exp (Real.pi ^ 2 / 6) :=
    hexplo.trans (Real.exp_le_exp.2 (by nlinarith))
  have hehi : Real.exp (Real.pi ^ 2 / 6) ≤ (23 / 10 : ℝ) ^ 2 := by
    have h := Real.exp_le_exp.2 (show Real.pi ^ 2 / 6 ≤ 33 / 40 + 33 / 40 by nlinarith)
    rw [Real.exp_add] at h
    exact h.trans (by nlinarith [Real.exp_pos (33 / 40)])
  constructor
  · nlinarith [mul_le_mul helo (show (21 / 5 : ℝ) ≤ 1 + Real.pi ^ 2 / 3 by nlinarith)
      (by norm_num : (0 : ℝ) ≤ 21 / 5) (Real.exp_pos (Real.pi ^ 2 / 6)).le]
  · have hfactor : 1 + Real.pi ^ 2 / 3 ≤ (43 / 10 : ℝ) := by nlinarith
    have h := mul_le_mul hehi hfactor (by positivity : 0 ≤ 1 + Real.pi ^ 2 / 3)
      (by norm_num : (0 : ℝ) ≤ (23 / 10 : ℝ) ^ 2)
    norm_num at h
    linarith

/-- The complete displayed chain of `lem:square`, including its explicit constant. -/
theorem quadratic_lagrange_sum (r : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ j : Fin (r + 1), |lagrangeWeight SquareSpaced.node j θ|) ≤
      Real.exp (Real.pi ^ 2 / 6) * (1 + Real.pi ^ 2 / 3) ∧
      Real.exp (Real.pi ^ 2 / 6) * (1 + Real.pi ^ 2 / 3) ≤ 23 :=
  ⟨(SquareSpaced.factor_le_twenty r θ hθ0 hθ1).trans quadratic_lagrange_constant.1,
    quadratic_lagrange_constant.2⟩

/-- Full earlier-node and interval conclusion of `lem:stencil`.
`unit` converts the mesh's integer coordinates to elapsed times, and
`unit * blockScale b * m` is the block's left endpoint. -/
theorem quadratic_stencil_earlier_nodes {m b k r j : ℕ} {unit : ℝ}
    (hu : 0 ≤ unit) (hb : 0 < b) (hk : k < m)
    (hm : 2 * r ^ 2 ≤ m) (hj : j ≤ r) :
    ∃ b' k' : ℕ, (b' = b ∨ b' + 1 = b) ∧ k' < m ∧
      gridIndex m b' k' ≤ gridIndex m b k ∧
      unit * gridCoord m b' k' =
        unit * gridCoord m b k - unit * blockScale b * (j : ℝ) ^ 2 ∧
      unit * blockScale b * (m : ℝ) / 2 ≤ unit * gridCoord m b' k' ∧
      unit * gridCoord m b' k' ≤ unit * gridCoord m b k := by
  obtain ⟨b', k', hblock, hk', hprior, _, hoff⟩ :=
    square_stencil_exists hb hk hm hj
  have hs : 0 ≤ blockScale b := by unfold blockScale; positivity
  have hus : 0 ≤ unit * blockScale b := mul_nonneg hu hs
  have hjm : 2 * (j : ℝ) ^ 2 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hj 2)).trans hm
  have hgap : 0 ≤ (m : ℝ) / 2 - (j : ℝ) ^ 2 := by linarith
  refine ⟨b', k', hblock, hk', hprior, ?_, ?_, ?_⟩
  · rw [hoff]
    ring
  · rw [hoff, gridCoord, ite_eq_right (Nat.ne_of_gt hb)]
    nlinarith [mul_nonneg hus hgap,
      mul_nonneg hus (show 0 ≤ (k : ℝ) by positivity)]
  · rw [hoff]
    nlinarith [mul_nonneg hus (sq_nonneg (j : ℝ))]

end SqrtDiffusion.CurrentUpper
