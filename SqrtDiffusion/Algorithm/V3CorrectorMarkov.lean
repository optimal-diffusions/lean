import SqrtDiffusion.Predictor.Retained.Markov

/-!
# Markov-type derivative bound by the sup norm on the panel (v3 `prop:remaining-drift`, Step 5)

Step 5 of the proof of `prop:remaining-drift` applies Markov's inequality for polynomials to the
Picard correction `Ḟ` on an interpolation subinterval `I_ι` (a polynomial of degree `< J` bounded by
`Ω` there): `|F̈| ≤ 2J²Ω/|I_ι|`.  Markov's inequality is not in the pinned Mathlib; the repository
substitute (`Predictor.Retained.Markov`) is Bernstein on the narrow ellipse plus a Cauchy estimate,
with constant `4e J(J+1)` instead of `2J²`.  The substitute there is stated through the nodal sup norm
(which costs the Lebesgue constant `4+2H_N`).  Here the bound is stated through the sup of the
interpolant itself on the panel, which removes the logarithm, and in the mean-value (Lipschitz) form
used by Step 5.
-/

noncomputable section

open Set Polynomial

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Markov-type bound for the Lobatto interpolant in terms of its own sup over the panel:
`‖(ℐ v)'(u)‖ ≤ 4e (N+1)(N+2) M/(b-a)` when `‖ℐ v‖ ≤ M` on `[a,b]` (`N+1` nodes). -/
theorem norm_retainedLobattoDeriv_le_of_sup {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ}
    (hu : u ∈ Icc a b) (v : Fin (N + 1) → E) {M : ℝ}
    (hM : ∀ y ∈ Icc a b, ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ ≤ M) :
    ‖retainedLobattoDeriv hN a b v u‖ ≤
      4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) * M / (b - a) := by
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_dual_vector'' ℝ (retainedLobattoDeriv hN a b v u)
  set D := retainedLobattoDeriv hN a b v u with hD
  set ℓL : E →ₗ[ℝ] ℝ := (ℓ : E →L[ℝ] ℝ).toLinearMap with hℓL
  set p := coordinatePolynomial (lobattoNode (N + 1) (by omega) a b) v ℓL with hp
  have hpe : ∀ y, p.eval y = ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y) :=
    fun y => coordinatePolynomial_eval _ v ℓL y
  have hpdeg : p.natDegree ≤ N := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have := coordinatePolynomial_degree_lt (lobattoNode (N + 1) (by omega) a b)
        (lobattoNode_injective (by omega : 2 ≤ N + 1) a b hab) v ℓL
      have h2 := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr this
      omega
  have hderiv : p.derivative.eval u = ℓ D := by
    have h1 : HasDerivAt (fun y => p.eval y) (p.derivative.eval u) u := p.hasDerivAt u
    have h2 : HasDerivAt (fun y => ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)) (ℓ D) u :=
      ℓ.hasFDerivAt.comp_hasDerivAt u (retained_hasDerivAt_lobattoInterpolate hN a b v u)
    have hfun : (fun y => p.eval y) =
        fun y => ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y) := funext hpe
    rw [hfun] at h1
    exact h1.unique h2
  have hM' : ∀ y : ℝ, y ∈ Icc a b → |p.eval y| ≤ M := by
    intro y hy
    rw [hpe]
    calc |ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)|
        = ‖ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ :=
          mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM y hy
  have hρ1 : 1 < rhoJ 1 (N + 1) := by
    unfold rhoJ; have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hmk := retained_abs_derivative_eval_le_markov_real hab hpdeg hM' hρ1 hu
  rw [hderiv, retainedMarkovRadius_eq] at hmk
  have hpow : rhoJ 1 (N + 1) ^ N ≤ Real.exp 1 :=
    rhoJ_pow_le_exp_of_le zero_le_one (Nat.succ_pos N) (Nat.le_succ N)
  have hM0 : 0 ≤ M := by
    have := hM' a ⟨le_rfl, hab.le⟩
    exact (abs_nonneg _).trans this
  have hq : 0 < 4 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hℓ' : ℓ D = ‖D‖ := by simpa using hℓ
  rw [← hℓ']
  refine (le_abs_self _).trans (hmk.trans ?_)
  rw [div_div_eq_mul_div]
  calc rhoJ 1 (N + 1) ^ N * M * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) / (b - a)
      ≤ Real.exp 1 * M * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) / (b - a) := by gcongr
    _ = _ := by ring

/-- Lipschitz form of the Markov-type bound for the Lobatto interpolant with `J` nodes bounded by
`M` on `[a,b]`: the constant is `4e J(J+1)/(b-a)`. -/
theorem lobattoInterpolate_dist_le_of_sup {J : ℕ} (hJ : 2 ≤ J) {a b : ℝ} (hab : a < b)
    (v : Fin J → E) {M : ℝ} (hM : ∀ y ∈ Icc a b, ‖lobattoInterpolate hJ a b v y‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖lobattoInterpolate hJ a b v y - lobattoInterpolate hJ a b v x‖ ≤
      4 * Real.exp 1 * ((J : ℝ) * ((J : ℝ) + 1)) * M / (b - a) * |y - x| := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hN : 0 < N := by omega
  have hd : ∀ w ∈ Icc a b, HasDerivWithinAt (lobattoInterpolate hJ a b v)
      (retainedLobattoDeriv hN a b v w) (Icc a b) w :=
    fun w _ => (retained_hasDerivAt_lobattoInterpolate hN a b v w).hasDerivWithinAt
  have hb : ∀ w ∈ Icc a b, ‖retainedLobattoDeriv hN a b v w‖ ≤
      4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) * M / (b - a) :=
    fun w hw => norm_retainedLobattoDeriv_le_of_sup hN hab hw v hM
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy
  push_cast
  convert this using 2
  ring

end SqrtDiffusion.Predictor
