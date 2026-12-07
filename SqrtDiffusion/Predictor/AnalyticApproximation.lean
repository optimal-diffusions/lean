import SqrtDiffusion.Predictor.BernsteinEllipseDef
import SqrtDiffusion.Predictor.InterpolationError
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Chebyshev approximation of analytic functions on a Bernstein ellipse

Let `f : ℂ → V` be complex differentiable on an open neighbourhood `U` of the closed
filled Bernstein ellipse `E_ρ([a, b])` of `BernsteinEllipseDef.lean`, and let
`‖f‖ ≤ M` on the boundary curve of that ellipse. The pullback `g(w) = f(J_{[a,b]}(w))` along
the affinely transported Joukowski map is analytic on the annulus `ρ⁻¹ ≤ ‖w‖ ≤ ρ`
(a neighbourhood of that closed annulus) and satisfies `g(w) = g(w⁻¹)`.

Cauchy's integral formula on the annulus, followed by the *finite* geometric expansions
of the two Cauchy kernels, gives an explicit finite Laurent sum plus remainders of
size `M / ((ρ - 1) ρ^N)` each. Symmetrizing in `w ↔ w⁻¹` turns the Laurent sum into a Chebyshev
sum: for every real `t ∈ [a, b]` and every `N`,

    ‖f t - ∑_{r ≤ N} T_r(panelCoordinate a b t) • C_r‖ ≤ 2 M / ((ρ - 1) ρ^N),

with the explicit contour coefficients `C_r = chebyshevContourCoeff` (`‖C_r‖ ≤ 2 M ρ^{-r}`),
which is precisely `chebyshevReconstruct a b C t`. No infinite series is used, so no
convergence theorem is needed, and the argument is valid in every complex Banach space `V` with no
dimension loss.

Choice of setting: `V` complex Banach and `f` complex-differentiable. This is the setting of
the manuscript (analytic continuation of the posterior mean to the Bernstein ellipse).
A merely real-analytic function on `[a, b]` has no uniform ellipse of analyticity.
The coefficients are real-panel Chebyshev coefficients; the existence of a monomial polynomial
`vectorPolynomialEval` with the same error (the hypothesis of the T4 transfer theorem) is in
`exists_vectorPolynomial_approximation`.
-/

noncomputable section

open Complex Metric Set
open scoped Real BigOperators

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### Cauchy's integral formula on an annulus -/

theorem annulus_cauchy_formula [CompleteSpace V] {G : ℂ → V} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hG : DifferentiableOn ℂ G Ω) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : closedBall (0 : ℂ) R \ ball 0 r ⊆ Ω) {w : ℂ} (hw1 : r < ‖w‖) (hw2 : ‖w‖ < R) :
    G w = (2 * π * I : ℂ)⁻¹ • ((∮ z in C(0, R), (z - w)⁻¹ • G z) -
      ∮ z in C(0, r), (z - w)⁻¹ • G z) := by
  have hR : 0 < R := hr.trans_le hrR
  have hdiff : ∀ z ∈ Ω, DifferentiableAt ℂ G z := fun z hz =>
    hG.differentiableAt (hΩ.mem_nhds hz)
  have hcont : ContinuousOn (dslope G w) (closedBall 0 R \ ball 0 r) := by
    intro z hz
    have hzΩ := hdiff z (hsub hz)
    by_cases hzw : z = w
    · subst hzw
      exact (continuousAt_dslope_same.2 hzΩ).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hzw).2 hzΩ.continuousAt).continuousWithinAt
  have hd : ∀ z ∈ (ball (0 : ℂ) R \ closedBall 0 r) \ {w}, DifferentiableAt ℂ (dslope G w) z := by
    intro z hz
    have hzw : z ≠ w := hz.2
    have hz' : z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      refine ⟨ball_subset_closedBall hz.1.1, ?_⟩
      intro h
      exact hz.1.2 (ball_subset_closedBall h)
    exact (differentiableAt_dslope_of_ne hzw).2 (hdiff z (hsub hz'))
  have hEq := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR
    (countable_singleton w) hcont hd
  -- on a circle of radius `ρ ≠ ‖w‖` the slope is the difference of two integrable terms
  have hcirc : ∀ ρ : ℝ, r ≤ ρ → ρ ≤ R → ρ ≠ ‖w‖ →
      CircleIntegrable (fun z => (z - w)⁻¹ • G z) 0 ρ ∧
      CircleIntegrable (fun z => (z - w)⁻¹ • G w) 0 ρ ∧
      (∮ z in C(0, ρ), dslope G w z) = (∮ z in C(0, ρ), (z - w)⁻¹ • G z) -
        (∮ z in C(0, ρ), (z - w)⁻¹) • G w := by
    intro ρ h1 h2 hρ
    have h0 : 0 ≤ ρ := (hr.trans_le h1).le
    have hwne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ w := by
      intro z hz hzw
      apply hρ
      rw [← hzw]
      simpa using hz.symm
    have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, z ∈ closedBall (0 : ℂ) R \ ball 0 r := by
      intro z hz
      have hz' : ‖z‖ = ρ := by simpa using hz
      refine ⟨?_, ?_⟩
      · simpa [hz'] using h2
      · simpa [hz'] using h1
    have hi : ContinuousOn (fun z => (z - w)⁻¹ • G z) (sphere (0 : ℂ) ρ) := by
      intro z hz
      have hzΩ := hdiff z (hsub (hsph z hz))
      exact (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (hwne z hz))).smul hzΩ.continuousAt).continuousWithinAt
    have hi2 : ContinuousOn (fun z : ℂ => (z - w)⁻¹ • G w) (sphere (0 : ℂ) ρ) := by
      intro z hz
      exact (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 (hwne z hz))).smul continuousAt_const).continuousWithinAt
    have hc1 := hi.circleIntegrable h0
    have hc2 := hi2.circleIntegrable h0
    refine ⟨hc1, hc2, ?_⟩
    have : (∮ z in C(0, ρ), dslope G w z) =
        ∮ z in C(0, ρ), ((z - w)⁻¹ • G z - (z - w)⁻¹ • G w) := by
      apply circleIntegral.integral_congr h0
      intro z hz
      simp only
      rw [dslope_of_ne _ (hwne z hz), slope_def_module, smul_sub]
    rw [this, circleIntegral.integral_sub hc1 hc2]
    congr 1
    exact circleIntegral.integral_smul_const (fun z : ℂ => (z - w)⁻¹) (G w) 0 ρ
  obtain ⟨_, _, hA⟩ := hcirc R hrR le_rfl hw2.ne'
  obtain ⟨_, _, hB⟩ := hcirc r le_rfl hrR hw1.ne
  have hI1 : (∮ z in C(0, R), (z - w)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := w) (R := R) (by simpa [mem_ball] using hw2)
  have hI2 : (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
    apply circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
    · intro z hz
      have : z ≠ w := by
        intro h; subst h
        have : ‖z‖ ≤ r := by simpa using hz
        linarith
      exact (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 this))).continuousWithinAt
    · intro z hz
      have : z ≠ w := by
        intro h; subst h
        have : ‖z‖ < r := by simpa using hz.1
        linarith
      exact (differentiableAt_id.sub_const w).inv (sub_ne_zero.2 this)
  rw [hA, hB, hI1, hI2, zero_smul, sub_zero] at hEq
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : (∮ z in C(0, R), (z - w)⁻¹ • G z) - ∮ z in C(0, r), (z - w)⁻¹ • G z
      = (2 * π * I : ℂ) • G w := by
    rw [← hEq]; abel
  rw [this, inv_smul_smul₀ h2pi]

/-! ### Kernel expansions and coefficient bounds -/

/-- The outer Laurent coefficient. -/
def outerCoeff (G : ℂ → V) (ρ : ℝ) (k : ℕ) : V :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z ^ (k + 1))⁻¹ • G z

/-- The inner Laurent coefficient (the circle `‖z‖ = ρ⁻¹`). -/
def innerCoeff (G : ℂ → V) (ρ : ℝ) (k : ℕ) : V :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ⁻¹), z ^ k • G z

theorem geom_outer (z w : ℂ) (hz : z ≠ 0) (hzw : z - w ≠ 0) (N : ℕ) :
    (z - w)⁻¹ = ∑ k ∈ Finset.range (N + 1), w ^ k * (z ^ (k + 1))⁻¹ +
      w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹ := by
  induction N with
  | zero => simp; field_simp; ring
  | succ n ih =>
    have key : w ^ (n + 1) * (z ^ (n + 1) * (z - w))⁻¹ =
        w ^ (n + 1) * (z ^ (n + 1 + 1))⁻¹ +
          w ^ (n + 1 + 1) * (z ^ (n + 1 + 1) * (z - w))⁻¹ := by
      field_simp; ring
    rw [Finset.sum_range_succ _ (n + 1), add_assoc, ← key]
    exact ih

theorem geom_inner (z w : ℂ) (hw : w ≠ 0) (hzw : z - w ≠ 0) (N : ℕ) :
    (z - w)⁻¹ = -∑ k ∈ Finset.range N, z ^ k * (w ^ (k + 1))⁻¹ +
      (z / w) ^ N * (z - w)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have key : (z / w) ^ n * (z - w)⁻¹ =
        -(z ^ n * (w ^ (n + 1))⁻¹) + (z / w) ^ (n + 1) * (z - w)⁻¹ := by
      rw [div_pow, div_pow]
      have : w ^ n ≠ 0 := pow_ne_zero n hw
      field_simp; ring
    rw [Finset.sum_range_succ, neg_add, add_assoc, ← key]
    exact ih


theorem outer_expansion {G : ℂ → V} {ρ : ℝ} (hρ : 0 < ρ) (hG : ContinuousOn G (sphere 0 ρ))
    {w : ℂ} (hw : ‖w‖ < ρ) (N : ℕ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z - w)⁻¹ • G z =
      ∑ k ∈ Finset.range (N + 1), w ^ k • outerCoeff G ρ k +
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ), (w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹) • G z := by
  have hz0 : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz h
    have : ‖z‖ = ρ := by simpa using hz
    rw [h, norm_zero] at this
    linarith
  have hzw : ∀ z ∈ sphere (0 : ℂ) ρ, z - w ≠ 0 := by
    intro z hz h
    have : ‖z‖ = ρ := by simpa using hz
    rw [sub_eq_zero.1 h] at this
    linarith
  have hint1 : ∀ k ∈ Finset.range (N + 1),
      CircleIntegrable (fun z => w ^ k • ((z ^ (k + 1))⁻¹ • G z)) 0 ρ := by
    intro k _
    apply ContinuousOn.circleIntegrable hρ.le
    exact continuousOn_const.smul (((continuousOn_id.pow (k + 1)).inv₀
      (fun z hz => pow_ne_zero _ (hz0 z hz))).smul hG)
  have hint2 : CircleIntegrable (fun z => (w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹) • G z) 0 ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    refine ContinuousOn.smul (continuousOn_const.mul ?_) hG
    exact (((continuousOn_id.pow (N + 1)).mul (continuousOn_id.sub continuousOn_const)).inv₀
      (fun z hz => mul_ne_zero (pow_ne_zero _ (hz0 z hz)) (hzw z hz)))
  have hcongr : (∮ z in C(0, ρ), (z - w)⁻¹ • G z) =
      ∮ z in C(0, ρ), (∑ k ∈ Finset.range (N + 1), w ^ k • ((z ^ (k + 1))⁻¹ • G z) +
        (w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹) • G z) := by
    apply circleIntegral.integral_congr hρ.le
    intro z hz
    simp only
    rw [geom_outer z w (hz0 z hz) (hzw z hz) N, add_smul, Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, mul_smul]
  rw [hcongr, circleIntegral.integral_add (CircleIntegrable.fun_sum _ hint1) hint2,
    circleIntegral.integral_fun_sum hint1, smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [circleIntegral.integral_smul, outerCoeff, smul_comm]

theorem inner_expansion {G : ℂ → V} {ρ : ℝ} (hρ : 0 < ρ) (hG : ContinuousOn G (sphere 0 ρ⁻¹))
    {w : ℂ} (hw : ρ⁻¹ < ‖w‖) (N : ℕ) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • G z =
      (2 * π * I : ℂ)⁻¹ • (∮ z in C(0, ρ⁻¹), ((z / w) ^ N * (z - w)⁻¹) • G z) -
      ∑ k ∈ Finset.range N, (w ^ (k + 1))⁻¹ • innerCoeff G ρ k := by
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hzw : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, z - w ≠ 0 := by
    intro z hz h
    have : ‖z‖ = ρ⁻¹ := by simpa using hz
    rw [sub_eq_zero.1 h] at this
    linarith
  have hint1 : ∀ k ∈ Finset.range N,
      CircleIntegrable (fun z => (w ^ (k + 1))⁻¹ • (z ^ k • G z)) 0 ρ⁻¹ := by
    intro k _
    apply ContinuousOn.circleIntegrable hρ'.le
    exact continuousOn_const.smul ((continuousOn_id.pow k).smul hG)
  have hint2 : CircleIntegrable (fun z => ((z / w) ^ N * (z - w)⁻¹) • G z) 0 ρ⁻¹ := by
    apply ContinuousOn.circleIntegrable hρ'.le
    refine ContinuousOn.smul (((continuousOn_id.div_const w).pow N).mul ?_) hG
    exact ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => hzw z hz))
  have hcongr : (∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • G z) =
      ∮ z in C(0, ρ⁻¹), (((z / w) ^ N * (z - w)⁻¹) • G z -
        ∑ k ∈ Finset.range N, (w ^ (k + 1))⁻¹ • (z ^ k • G z)) := by
    apply circleIntegral.integral_congr hρ'.le
    intro z hz
    simp only
    have hg := geom_inner z w hw0 (hzw z hz) N
    conv_lhs => rw [hg]
    rw [add_smul, neg_smul, Finset.sum_smul, add_comm, ← sub_eq_add_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, mul_comm]
  rw [hcongr, circleIntegral.integral_sub hint2 (CircleIntegrable.fun_sum _ hint1),
    circleIntegral.integral_fun_sum hint1, smul_sub, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [circleIntegral.integral_smul, innerCoeff, smul_comm]

theorem norm_outerCoeff_le {G : ℂ → V} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖G z‖ ≤ M) (k : ℕ) :
    ‖outerCoeff G ρ k‖ ≤ M / ρ ^ k := by
  unfold outerCoeff
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le
    (C := (ρ ^ (k + 1))⁻¹ * M) ?_).trans (le_of_eq ?_)
  · intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_smul, norm_inv, norm_pow, hz']
    exact mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
  · field_simp
    ring

theorem norm_innerCoeff_le {G : ℂ → V} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, ‖G z‖ ≤ M) (k : ℕ) :
    ‖innerCoeff G ρ k‖ ≤ M / ρ ^ (k + 1) := by
  unfold innerCoeff
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ'.le
    (C := (ρ⁻¹) ^ k * M) ?_).trans (le_of_eq ?_)
  · intro z hz
    have hz' : ‖z‖ = ρ⁻¹ := by simpa using hz
    rw [norm_smul, norm_pow, hz']
    exact mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
  · rw [inv_pow]
    field_simp
    ring

theorem norm_outer_remainder_le {G : ℂ → V} {ρ M : ℝ} (hρ : 1 < ρ)
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖G z‖ ≤ M) {w : ℂ} (hw : ‖w‖ = 1) (N : ℕ) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ), (w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹) • G z‖ ≤
      M / ((ρ - 1) * ρ ^ N) := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.2 hρ
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ0.le
    (C := (ρ ^ (N + 1))⁻¹ * (ρ - 1)⁻¹ * M) ?_).trans (le_of_eq ?_)
  · intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    have hzw : ρ - 1 ≤ ‖z - w‖ := by
      have := norm_sub_norm_le z w
      rw [hz', hw] at this
      exact this
    rw [norm_smul, norm_mul, norm_pow, hw, one_pow, one_mul, norm_inv, norm_mul, norm_pow, hz']
    have h1 : (ρ ^ (N + 1) * ‖z - w‖)⁻¹ ≤ (ρ ^ (N + 1))⁻¹ * (ρ - 1)⁻¹ := by
      rw [mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hρ1 hzw) (by positivity)
    exact mul_le_mul h1 (hM z hz) (norm_nonneg _) (by positivity)
  · field_simp
    ring

theorem norm_inner_remainder_le {G : ℂ → V} {ρ M : ℝ} (hρ : 1 < ρ)
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, ‖G z‖ ≤ M) {w : ℂ} (hw : ‖w‖ = 1) (N : ℕ) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ⁻¹), ((z / w) ^ N * (z - w)⁻¹) • G z‖ ≤
      M / ((ρ - 1) * ρ ^ N) := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.2 hρ
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hlt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ'.le
    (C := (ρ⁻¹) ^ N * (1 - ρ⁻¹)⁻¹ * M) ?_).trans (le_of_eq ?_)
  · intro z hz
    have hz' : ‖z‖ = ρ⁻¹ := by simpa using hz
    have hzw : 1 - ρ⁻¹ ≤ ‖z - w‖ := by
      have := norm_sub_norm_le w z
      rw [hz', hw, norm_sub_rev] at this
      exact this
    have h0 : 0 < 1 - ρ⁻¹ := sub_pos.2 hlt
    rw [norm_smul, norm_mul, norm_pow, norm_div, hw, div_one, hz', norm_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ h0 hzw) (by positivity))
      (hM z hz) (norm_nonneg _) (by positivity)
  · have : (1 - ρ⁻¹) = (ρ - 1) / ρ := by field_simp
    rw [this, inv_pow]
    field_simp

/-! ### Chebyshev polynomials at Joukowski points -/

open Polynomial in
theorem chebyshevT_eval_joukowski {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    ((Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (joukowskiMap w)) = (w ^ n + (w ^ n)⁻¹) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp [joukowskiMap]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have := Chebyshev.T_add_two ℂ (n : ℤ)
      push_cast
      rw [this, eval_sub, eval_mul, eval_mul, eval_X, eval_ofNat]
      push_cast at h1 h0
      rw [h1, h0, joukowskiMap]
      have : w ^ n ≠ 0 := pow_ne_zero n hw
      field_simp
      ring

open Polynomial in
theorem chebyshevT_real_eval_cast (n : ℕ) (x : ℝ) :
    (((Chebyshev.T ℝ (n : ℤ)).eval x : ℝ) : ℂ) = (Chebyshev.T ℂ (n : ℤ)).eval (x : ℂ) := by
  have h1 := Chebyshev.map_T Complex.ofRealHom (n : ℤ)
  have h2 := Polynomial.eval₂_at_apply (p := Chebyshev.T ℝ (n : ℤ)) Complex.ofRealHom x
  rw [← h1, Polynomial.eval_map]
  simpa using h2.symm

/-! ### Laurent partial sums with explicit remainders -/

/-- The finite Laurent partial sum of `G` on the annulus `ρ⁻¹ ≤ ‖w‖ ≤ ρ`: nonnegative powers
`w^k` up to `N` with outer coefficients, negative powers `w^{-(k+1)}`, `k < N`, with
inner coefficients. -/
def laurentPartial (G : ℂ → V) (ρ : ℝ) (N : ℕ) (w : ℂ) : V :=
  ∑ k ∈ Finset.range (N + 1), w ^ k • outerCoeff G ρ k +
    ∑ k ∈ Finset.range N, (w ^ (k + 1))⁻¹ • innerCoeff G ρ k

theorem sphere_subset_annulus {r R ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ R) :
    sphere (0 : ℂ) ρ ⊆ closedBall (0 : ℂ) R \ ball 0 r := by
  intro z hz
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact ⟨by simpa [hz'] using h2, by simpa [hz'] using h1⟩

/-- Error of the Laurent partial sum on the unit circle. The function `G` must be complex
differentiable on an open set containing the closed annulus `ρ⁻¹ ≤ ‖w‖ ≤ ρ` and bounded by `M`
on its two boundary circles. -/
theorem norm_sub_laurentPartial_le [CompleteSpace V] {G : ℂ → V} {Ω : Set ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hΩ : IsOpen Ω) (hG : DifferentiableOn ℂ G Ω)
    (hsub : closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹ ⊆ Ω)
    (hMout : ∀ z ∈ sphere (0 : ℂ) ρ, ‖G z‖ ≤ M)
    (hMin : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, ‖G z‖ ≤ M) {w : ℂ} (hw : ‖w‖ = 1) (N : ℕ) :
    ‖G w - laurentPartial G ρ N w‖ ≤ 2 * (M / ((ρ - 1) * ρ ^ N)) := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hlt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hle : ρ⁻¹ ≤ ρ := (hlt.trans hρ).le
  have hcOut : ContinuousOn G (sphere 0 ρ) :=
    hG.continuousOn.mono ((sphere_subset_annulus hle le_rfl).trans hsub)
  have hcIn : ContinuousOn G (sphere 0 ρ⁻¹) :=
    hG.continuousOn.mono ((sphere_subset_annulus le_rfl hle).trans hsub)
  have hF := annulus_cauchy_formula hΩ hG hρ' hle hsub (w := w) (by rw [hw]; exact hlt)
    (by rw [hw]; exact hρ)
  rw [smul_sub] at hF
  have hout := outer_expansion hρ0 hcOut (w := w) (by rw [hw]; exact hρ) N
  have hin := inner_expansion hρ0 hcIn (w := w) (by rw [hw]; exact hlt) N
  have key : G w - laurentPartial G ρ N w =
      (2 * π * I : ℂ)⁻¹ • (∮ z in C(0, ρ), (w ^ (N + 1) * (z ^ (N + 1) * (z - w))⁻¹) • G z) -
      (2 * π * I : ℂ)⁻¹ • (∮ z in C(0, ρ⁻¹), ((z / w) ^ N * (z - w)⁻¹) • G z) := by
    rw [hF, hout, hin, laurentPartial]
    abel
  rw [key]
  have := (norm_sub_le _ _).trans (add_le_add (norm_outer_remainder_le hρ hMout hw N)
    (norm_inner_remainder_le hρ hMin hw N))
  linarith

/-! ### Chebyshev coefficients and symmetrization -/

/-- The Chebyshev contour coefficients of an annulus function `G`, in the normalization
`f = ∑ C_r T_r` (so `C_0` is half of the classical `c_0`). `C_0` is the outer Laurent
coefficient `(2πi)⁻¹ ∮_{|z|=ρ} G(z) z⁻¹ dz`, and for `r ≥ 1`
`C_r = (2πi)⁻¹ ∮_{|z|=ρ} G(z) z^{-r-1} dz + (2πi)⁻¹ ∮_{|z|=ρ⁻¹} G(z) z^{r-1} dz`.
For `G(z) = G(z⁻¹)` the two terms are equal (not used or proved here); no symmetry
is needed for the approximation bounds. -/
def chebyshevContourCoeff (G : ℂ → V) (ρ : ℝ) : ℕ → V
  | 0 => outerCoeff G ρ 0
  | k + 1 => outerCoeff G ρ (k + 1) + innerCoeff G ρ k

theorem laurentPartial_add_inv (G : ℂ → V) (ρ : ℝ) (N : ℕ) (w : ℂ) :
    laurentPartial G ρ N w + laurentPartial G ρ N w⁻¹ =
      ∑ r ∈ Finset.range (N + 1), (w ^ r + (w ^ r)⁻¹) • chebyshevContourCoeff G ρ r := by
  unfold laurentPartial
  rw [Finset.sum_range_succ' (fun r => (w ^ r + (w ^ r)⁻¹) • chebyshevContourCoeff G ρ r) N,
    Finset.sum_range_succ' (fun k => w ^ k • outerCoeff G ρ k) N,
    Finset.sum_range_succ' (fun k => w⁻¹ ^ k • outerCoeff G ρ k) N]
  simp only [chebyshevContourCoeff, pow_zero, inv_one, add_smul, smul_add, one_smul,
    Finset.sum_add_distrib, inv_pow, inv_inv]
  abel

/-- Chebyshev partial sum in the Joukowski coordinate on the unit circle: the Laurent
remainders, symmetrized under `w ↦ w⁻¹`, give error `2 M / ((ρ - 1) ρ^N)`. -/
theorem norm_sub_chebyshevSum_le [CompleteSpace V] {G : ℂ → V} {Ω : Set ℂ} {ρ M : ℝ}
    (hρ : 1 < ρ) (hΩ : IsOpen Ω) (hG : DifferentiableOn ℂ G Ω)
    (hsub : closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹ ⊆ Ω)
    (hMout : ∀ z ∈ sphere (0 : ℂ) ρ, ‖G z‖ ≤ M)
    (hMin : ∀ z ∈ sphere (0 : ℂ) ρ⁻¹, ‖G z‖ ≤ M)
    (hsymm : ∀ w : ℂ, ‖w‖ = 1 → G w⁻¹ = G w) {w : ℂ} (hw : ‖w‖ = 1) (N : ℕ) :
    ‖G w - ∑ r ∈ Finset.range (N + 1),
        (Polynomial.eval (joukowskiMap w) (Polynomial.Chebyshev.T ℂ (r : ℤ))) •
          chebyshevContourCoeff G ρ r‖ ≤ 2 * (M / ((ρ - 1) * ρ ^ N)) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have hwi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have e1 := norm_sub_laurentPartial_le hρ hΩ hG hsub hMout hMin hw N
  have e2 := norm_sub_laurentPartial_le hρ hΩ hG hsub hMout hMin hwi N
  set S : V := ∑ r ∈ Finset.range (N + 1),
        (Polynomial.eval (joukowskiMap w) (Polynomial.Chebyshev.T ℂ (r : ℤ))) •
          chebyshevContourCoeff G ρ r with hS
  have h2S : (2 : ℂ) • S =
      ∑ r ∈ Finset.range (N + 1), (w ^ r + (w ^ r)⁻¹) • chebyshevContourCoeff G ρ r := by
    rw [hS, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [chebyshevT_eval_joukowski hw0, smul_smul]
    congr 1
    ring
  have key : (2 : ℂ) • (G w - S) =
      (G w - laurentPartial G ρ N w) + (G w⁻¹ - laurentPartial G ρ N w⁻¹) := by
    rw [smul_sub, h2S, ← laurentPartial_add_inv, hsymm w hw, two_smul]
    abel
  have hn : ‖(2 : ℂ) • (G w - S)‖ = 2 * ‖G w - S‖ := by
    rw [norm_smul]; simp
  have : 2 * ‖G w - S‖ ≤ 2 * (2 * (M / ((ρ - 1) * ρ ^ N))) := by
    rw [← hn, key]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * (M / ((ρ - 1) * ρ ^ N)) + 2 * (M / ((ρ - 1) * ρ ^ N)) := add_le_add e1 e2
      _ = _ := by ring
  linarith


/-! ### Pullback to the annulus and the real panel -/

/-- The pullback `w ↦ f(J_{[a,b]}(w))` of `f` along the transported Joukowski map. -/
def joukowskiPullback (a b : ℝ) (f : ℂ → V) (w : ℂ) : V := f (joukowskiImage a b w)

/-- The open set of `w ≠ 0` mapped into `U` by the Joukowski map. -/
def pullbackDomain (a b : ℝ) (U : Set ℂ) : Set ℂ :=
  {w | w ≠ 0 ∧ joukowskiImage a b w ∈ U}

theorem differentiableAt_joukowskiImage (a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (joukowskiImage a b) w := by
  unfold joukowskiImage joukowskiMap
  fun_prop (disch := exact hw)

theorem isOpen_pullbackDomain (a b : ℝ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (pullbackDomain a b U) := by
  have hc : ContinuousOn (joukowskiImage a b) {0}ᶜ := fun w hw =>
    (differentiableAt_joukowskiImage a b hw).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_compl_singleton hU

theorem differentiableOn_pullback (a b : ℝ) {U : Set ℂ} {f : ℂ → V} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (joukowskiPullback a b f) (pullbackDomain a b U) := by
  intro w hw
  have h1 := differentiableAt_joukowskiImage a b hw.1
  exact ((hf.differentiableAt (hU.mem_nhds hw.2)).comp w h1).differentiableWithinAt

/-- A real panel point `t ∈ [a, b]` is the Joukowski image of a point of the unit circle,
and the corresponding standard coordinate is `panelCoordinate a b t`. -/
theorem exists_unit_circle_joukowskiImage {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ joukowskiMap w = (panelCoordinate a b t : ℂ) ∧
      joukowskiImage a b w = (t : ℂ) := by
  have hx : panelCoordinate a b t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_panelCoordinate_le_one hab ht)
  obtain ⟨w, hw, hJ⟩ := joukowskiMap_unit_circle hx
  refine ⟨w, hw, hJ, ?_⟩
  rw [joukowskiImage, hJ]
  have hne : (b - a : ℝ) ≠ 0 := ne_of_gt (sub_pos.2 hab)
  have : ((a + b) / 2 : ℝ) + (b - a) / 2 * panelCoordinate a b t = t := by
    unfold panelCoordinate; field_simp; ring
  exact_mod_cast this

omit [NormedSpace ℂ V] in
/-- The pullback bound on both boundary circles of the annulus, from the bound on the
Bernstein ellipse curve. -/
theorem pullback_sphere_bounds {a b ρ M : ℝ} {f : ℂ → V}
    (hM : ∀ z ∈ joukowskiEllipse a b ρ, ‖f z‖ ≤ M) :
    (∀ w ∈ sphere (0 : ℂ) ρ, ‖joukowskiPullback a b f w‖ ≤ M) ∧
    (∀ w ∈ sphere (0 : ℂ) ρ⁻¹, ‖joukowskiPullback a b f w‖ ≤ M) := by
  refine ⟨fun w hw => hM _ ⟨w, by simpa using hw, rfl⟩, fun w hw => ?_⟩
  have hw' : ‖w‖ = ρ⁻¹ := by simpa using hw
  refine hM _ ⟨w⁻¹, ?_, (joukowskiImage_inv a b w).symm⟩
  rw [norm_inv, hw', inv_inv]

/-- The Chebyshev contour coefficients of an analytic function on the Bernstein ellipse. -/
abbrev chebyshevEllipseCoeff (a b ρ : ℝ) (f : ℂ → V) (r : ℕ) : V :=
  chebyshevContourCoeff (joukowskiPullback a b f) ρ r

/-- **Coefficient decay.** `‖C_r‖ ≤ 2 M ρ^{-r}` for all `r`. -/
theorem norm_chebyshevEllipseCoeff_le {a b ρ M : ℝ} {f : ℂ → V} (hρ : 1 < ρ)
    (hM : ∀ z ∈ joukowskiEllipse a b ρ, ‖f z‖ ≤ M) (r : ℕ) :
    ‖chebyshevEllipseCoeff a b ρ f r‖ ≤ 2 * M / ρ ^ r := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  obtain ⟨hout, hin⟩ := pullback_sphere_bounds hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hout ρ (by simp [abs_of_pos hρ0]))
  have hrρ : 0 < ρ ^ r := pow_pos hρ0 r
  cases r with
  | zero =>
    have := norm_outerCoeff_le hρ0 hout 0
    simp only [chebyshevEllipseCoeff, chebyshevContourCoeff, pow_zero, div_one] at this ⊢
    linarith
  | succ k =>
    have h1 := norm_outerCoeff_le hρ0 hout (k + 1)
    have h2 := norm_innerCoeff_le hρ0 hin k
    simp only [chebyshevEllipseCoeff, chebyshevContourCoeff]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ M / ρ ^ (k + 1) + M / ρ ^ (k + 1) := add_le_add h1 h2
      _ = 2 * M / ρ ^ (k + 1) := by ring

/-- **Chebyshev approximation on the Bernstein ellipse.** If `f` is complex differentiable on an
open set `U` containing the closed filled Bernstein ellipse `E_ρ([a, b])` and bounded by `M` on
its boundary curve, then for every `N` the Chebyshev partial sum with the explicit contour
coefficients approximates `f` uniformly on the real panel with error `2 M / ((ρ - 1) ρ^N)`. -/
theorem norm_sub_chebyshevReconstruct_le [CompleteSpace V] {a b ρ M : ℝ} {f : ℂ → V}
    (hab : a < b) (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hsub : joukowskiFilledEllipse a b ρ ⊆ U)
    (hM : ∀ z ∈ joukowskiEllipse a b ρ, ‖f z‖ ≤ M) (N : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f (t : ℂ) - chebyshevReconstruct a b
        (fun r : Fin (N + 1) => chebyshevEllipseCoeff a b ρ f r) t‖ ≤
      2 * M / ((ρ - 1) * ρ ^ N) := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hlt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  obtain ⟨hout, hin⟩ := pullback_sphere_bounds hM
  have hsubΩ : closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹ ⊆ pullbackDomain a b U := by
    intro w hw
    have h2 : ‖w‖ ≤ ρ := by simpa using hw.1
    have h1 : ρ⁻¹ ≤ ‖w‖ := by simpa using hw.2
    refine ⟨?_, hsub (joukowskiImage_mem_filled hρ.le h1 h2)⟩
    intro h; rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 hρ')
  obtain ⟨w, hw, hJ, hImg⟩ := exists_unit_circle_joukowskiImage hab ht
  have hsymm : ∀ w : ℂ, ‖w‖ = 1 → joukowskiPullback a b f w⁻¹ = joukowskiPullback a b f w := by
    intro w _
    simp [joukowskiPullback]
  have key := norm_sub_chebyshevSum_le hρ (isOpen_pullbackDomain a b hU)
    (differentiableOn_pullback a b hU hf) hsubΩ hout hin hsymm hw N
  have hGw : joukowskiPullback a b f w = f (t : ℂ) := by
    simp [joukowskiPullback, hImg]
  have hsum : ∑ r ∈ Finset.range (N + 1),
        (Polynomial.eval (joukowskiMap w) (Polynomial.Chebyshev.T ℂ (r : ℤ))) •
          chebyshevContourCoeff (joukowskiPullback a b f) ρ r =
      chebyshevReconstruct a b (fun r : Fin (N + 1) => chebyshevEllipseCoeff a b ρ f r) t := by
    rw [chebyshevReconstruct, ← Finset.sum_range
      (fun r => (Polynomial.eval (panelCoordinate a b t) (Polynomial.Chebyshev.T ℝ (r : ℤ))) •
        chebyshevEllipseCoeff a b ρ f r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [hJ, ← chebyshevT_real_eval_cast, Complex.coe_smul]
  rw [hGw, hsum] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-! ### From Chebyshev form to the monomial form of the T4 transfer theorem -/

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Every finite Chebyshev expansion on a real panel is a vector polynomial in the monomial
basis `1, t, …, t^N` (with coefficients in the same vector space). -/
theorem exists_vectorPolynomialEval_eq_chebyshevReconstruct {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (c : Fin (N + 1) → E) :
    ∃ d : Fin (N + 1) → E, ∀ u : ℝ, chebyshevReconstruct a b c u = vectorPolynomialEval d u := by
  let q : Fin (N + 1) → Polynomial ℝ := fun r =>
    (Polynomial.Chebyshev.T ℝ ((r : ℕ) : ℤ)).comp (panelCoordinatePolynomial a b)
  have hdeg : ∀ r, (q r).natDegree < N + 1 := by
    intro r
    have h1 : (q r).natDegree ≤ (r : ℕ) * 1 := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hT : (Polynomial.Chebyshev.T ℝ ((r : ℕ) : ℤ)).natDegree = (r : ℕ) := by
        rw [Polynomial.Chebyshev.natDegree_T]; simp
      have hp : (panelCoordinatePolynomial a b).natDegree ≤ 1 := by
        unfold panelCoordinatePolynomial
        exact Polynomial.natDegree_linear_le
      rw [hT]
      exact Nat.mul_le_mul_left _ hp
    have := r.isLt
    omega
  refine ⟨fun s => ∑ r : Fin (N + 1), (q r).coeff s • c r, fun u => ?_⟩
  simp only [chebyshevReconstruct, vectorPolynomialEval, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hq : (q r).eval u =
      (Polynomial.eval (panelCoordinate a b u) (Polynomial.Chebyshev.T ℝ ((r : ℕ) : ℤ))) := by
    simp [q, Polynomial.eval_comp]
  rw [← hq, Polynomial.eval_eq_sum_range' (hdeg r), ← Fin.sum_univ_eq_sum_range
    (fun i => (q r).coeff i * u ^ i) (N + 1), Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm]

/-- **Existence of the approximating polynomial.** For `f` complex differentiable on an open
neighbourhood `U` of the closed Bernstein ellipse `E_ρ([a, b])`, bounded by `M` on its boundary
curve, and every degree `N`, there are monomial coefficients `d` with
`‖f t - ∑_{r ≤ N} t^r • d r‖ ≤ 2 M / ((ρ - 1) ρ^N)` for all `t ∈ [a, b]`. -/
theorem exists_vectorPolynomial_approximation [CompleteSpace V] {a b ρ M : ℝ} {f : ℂ → V}
    (hab : a < b) (hρ : 1 < ρ) {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hsub : joukowskiFilledEllipse a b ρ ⊆ U)
    (hM : ∀ z ∈ joukowskiEllipse a b ρ, ‖f z‖ ≤ M) (N : ℕ) :
    ∃ d : Fin (N + 1) → V, ∀ t ∈ Icc a b,
      ‖f (t : ℂ) - vectorPolynomialEval d t‖ ≤ 2 * M / ((ρ - 1) * ρ ^ N) := by
  obtain ⟨d, hd⟩ := exists_vectorPolynomialEval_eq_chebyshevReconstruct (N := N) a b
    (fun r : Fin (N + 1) => chebyshevEllipseCoeff a b ρ f r)
  refine ⟨d, fun t ht => ?_⟩
  rw [← hd t]
  exact norm_sub_chebyshevReconstruct_le hab hρ hU hf hsub hM N ht

end SqrtDiffusion.Predictor
