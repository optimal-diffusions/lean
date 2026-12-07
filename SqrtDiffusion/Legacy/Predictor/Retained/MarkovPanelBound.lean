import SqrtDiffusion.Predictor.Retained.Markov

/-! Whole-panel Markov control without a nodal Lebesgue loss.
This is the local polynomial estimate used in the corrector source argument.
The proof specializes the existing scalar Markov supplier by real duality.
-/
noncomputable section
open Set Polynomial
namespace SqrtDiffusion.Predictor
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_retainedLobattoDeriv_le_of_interpolant_bound (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ}
    (hu : u ∈ Icc a b) (v : Fin (N + 1) → E) {M : ℝ}
    (hpanel : ∀ x ∈ Icc a b, ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v x‖ ≤ M) :
    ‖retainedLobattoDeriv hN a b v u‖ ≤
      4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) / (b - a) *
        M := by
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
  have hM : ∀ y : ℝ, y ∈ Icc a b → |p.eval y| ≤ M := by
    intro y hy
    rw [hpe]
    calc |ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)|
        = ‖ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ :=
          mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg _)
      _ ≤ M := by
          rw [one_mul]; exact hpanel y hy
  have hρ1 : 1 < rhoJ 1 (N + 1) := by
    unfold rhoJ; have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hmk := retained_abs_derivative_eval_le_markov_real hab hpdeg hM hρ1 hu
  rw [hderiv, retainedMarkovRadius_eq] at hmk
  have hpow : rhoJ 1 (N + 1) ^ N ≤ Real.exp 1 :=
    rhoJ_pow_le_exp_of_le zero_le_one (Nat.succ_pos N) (Nat.le_succ N)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hpanel a ⟨le_rfl, hab.le⟩)
  have hq : 0 < 4 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hℓ' : ℓ D = ‖D‖ := by simpa using hℓ
  rw [← hℓ']
  refine (le_abs_self _).trans (hmk.trans ?_)
  rw [div_div_eq_mul_div]
  calc rhoJ 1 (N + 1) ^ N * M * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) /
        (b - a)
      ≤ Real.exp 1 * M * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) /
        (b - a) := by gcongr
    _ = _ := by ring


end SqrtDiffusion.Predictor
