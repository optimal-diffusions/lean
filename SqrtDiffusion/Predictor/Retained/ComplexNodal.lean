import SqrtDiffusion.Predictor.Retained.ComplexOperator

/-!
# Narrow-ellipse nodal bounds for the retained operator (`eq:picard-narrow-operators`)

Bounds on `E_{ρ_J}(I_ι)`, `ρ_J = 1 + c_ρ/J`, `J = N + 1`, for *arbitrary* nodal data `v` with
`‖v k‖ ≤ B` on the subintervals `k ≤ ι` (the restriction to the preceding subintervals), in the
complex extension `retainedCPiece` of `ComplexOperator`:

* `‖𝒰f(z)‖ ≤ e e^{c_ρ} Λ² B ‖z - s‖ ≤ 3e e^{c_ρ} Λ² B h`
  (the manuscript's `‖𝒰f‖_{ρ_J} ≲ h log(J+1) ‖f‖_nodes`, with `Λ² = (4 + 2H_N)²` replacing
  `log(J+1)` because the log-free partial integration `eq:partial-integration` is not formalized);
* `‖∂_u 𝒰f(z)‖ ≤ e e^{c_ρ} Λ² (1 + 30 e (N+1)(N+2)) B`
  (`‖∂_u𝒰f‖_{ρ_J} ≲ J² log(J+1) ‖f‖_nodes`; Markov's inequality replaced by the elementary
  Markov-type bound of `Markov.lean`, extended to the ellipse by Bernstein's inequality for the
  derivative polynomial).

The remaining line of `eq:picard-narrow-operators`, `|ω_{u_+} 𝒱 f| ≲ J h ‖f‖_nodes`, involves only the
real nodal values and the real number `ω_{u_+}`; it is `norm_omega_smul_retainedScaledCoefficient_le`
of `Bounds.lean`, which applies verbatim to complex normed `V`.
-/

noncomputable section

open Set Polynomial

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}

/-! ### Bernstein's inequality for the derivative of a Chebyshev expansion -/

theorem exists_polynomial_chebyshevReconstructDerivC (a b : ℝ) (c : Fin (N + 1) → V)
    (φ : StrongDual ℂ V) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ N ∧
      ∀ z, φ (chebyshevReconstructDerivC a b c z) = q.eval z := by
  refine ⟨∑ r : Fin (N + 1), C (2 / ((b - a : ℝ) : ℂ) * φ (c r)) *
      (derivative (Chebyshev.T ℂ ((r : ℕ) : ℤ))).comp (panelCoordinatePolynomialC a b), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_comp_le.trans ?_
    have h1 : (panelCoordinatePolynomialC a b).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans zero_le_one))
      exact natDegree_mul_le.trans (by simp)
    have h2 : (derivative (Chebyshev.T ℂ ((r : ℕ) : ℤ))).natDegree ≤ N := by
      refine natDegree_derivative_le _ |>.trans ?_
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      have := r.isLt
      omega
    calc _ ≤ N * 1 := Nat.mul_le_mul h2 h1
      _ = N := mul_one N
  · intro z
    simp only [chebyshevReconstructDerivC, map_sum, map_smul, smul_eq_mul, eval_finsetSum,
      eval_mul, eval_C, eval_comp, panelCoordinatePolynomialC_eval]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- **Bernstein's inequality for the derivative.** If `‖(Σ T_r c_r)'‖ ≤ M` on the real interval
`[a, b]` then `‖(Σ T_r c_r)'‖ ≤ ρ^N M` on `E_ρ([a, b])`. -/
theorem norm_chebyshevReconstructDerivC_le_pow_mul {a b : ℝ} (hab : a < b) (c : Fin (N + 1) → V)
    {M : ℝ} (hM : ∀ y : ℝ, y ∈ Icc a b → ‖chebyshevReconstructDerivC a b c (y : ℂ)‖ ≤ M)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructDerivC a b c u‖ ≤ ρ ^ N * M :=
  bernstein_inequality_panel_vector hab _ (exists_polynomial_chebyshevReconstructDerivC a b c) hM hu

/-- At real points, the complex derivative of the interpolant is the real derivative
`retainedLobattoDeriv` of `Markov.lean`. -/
theorem retainedC_chebyshevReconstructDerivC_ofReal (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (g : Fin (N + 1) → V) (y : ℝ) :
    chebyshevReconstructDerivC a b (lobattoChebyshevCoefficient N g) (y : ℂ) =
      retainedLobattoDeriv hN a b g y := by
  have hc := hasDerivAt_lobattoInterpolateC N a b g (y : ℂ)
  have h1 : HasDerivAt ((lobattoInterpolateC N a b g) ∘ ((↑) : ℝ → ℂ))
      ((1 : ℂ) • chebyshevReconstructDerivC a b (lobattoChebyshevCoefficient N g) (y : ℂ)) y :=
    hc.scomp (𝕜 := ℝ) y (Complex.ofRealCLM.hasDerivAt (x := y))
  have h2 := retained_hasDerivAt_lobattoInterpolate hN a b g y
  have hfun : ((lobattoInterpolateC N a b g) ∘ ((↑) : ℝ → ℂ)) =
      lobattoInterpolate (by omega : 2 ≤ N + 1) a b g := by
    funext t
    exact lobattoInterpolateC_ofReal hN hab g t
  rw [hfun] at h1
  rw [one_smul] at h1
  exact h1.unique h2

/-- **Markov-type bound for the complex derivative on `E_ρ`**: for nodal data `g` and `ρ ≥ 1`,
`‖(ℐ_{J,I} g)'(z)‖ ≤ ρ^N · 4e(N+1)(N+2)/(b - a) · Λ ‖g‖` on `E_ρ([a, b])`. -/
theorem norm_chebyshevReconstructDerivC_lobatto_le (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (g : Fin (N + 1) → V) {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructDerivC a b (lobattoChebyshevCoefficient N g) u‖ ≤
      ρ ^ N * (4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) / (b - a) *
        (retainedLebesgue N * ‖g‖)) :=
  norm_chebyshevReconstructDerivC_le_pow_mul hab _ (fun y hy => by
    rw [retainedC_chebyshevReconstructDerivC_ofReal hN hab]
    exact norm_retainedLobattoDeriv_le hN hab hy g) hu

/-! ### The nodal bounds on the narrow ellipse -/

/-- The constant of the narrow-ellipse derivative bound:
`e e^{c_ρ} Λ² (1 + 30 e (N+1)(N+2))` (`J² log(J+1)` in the manuscript). -/
def retainedCDerivConstant (N : ℕ) (cρ : ℝ) : ℝ :=
  Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 *
    (1 + 30 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)))

theorem retainedCDerivConstant_nonneg (N : ℕ) (cρ : ℝ) : 0 ≤ retainedCDerivConstant N cρ := by
  unfold retainedCDerivConstant
  have := retainedLebesgue_pos N
  positivity

section Narrow

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → V)

include hm

/-- **Narrow-ellipse value bound** (`eq:picard-narrow-operators`, first line, complex part): if
`‖v k‖ ≤ B` for `k ≤ ι`, `3h ≤ 1`, `0 ≤ c_ρ ≤ 2`, then for `z ∈ E_{ρ_J}(I_ι)`,
`‖(𝒰f)(z)‖ ≤ e e^{c_ρ} Λ² B ‖z - s‖`. -/
theorem norm_retainedCPiece_rhoJ_le (h3 : 3 * h ≤ 1) {cρ : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2)
    (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPiece hN s x v i z‖ ≤
      Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 * B * ‖z - (s : ℂ)‖ := by
  have hρ1 := one_le_rhoJ hc0 (N + 1)
  have hρ2 := retainedC_rhoJ_le_two hN hc2
  have hab := retainedMesh_lt hm i
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hg := norm_retainedNormalizedNodes_le hN hm v i hB
  have hI : ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x v i) z‖ ≤
      Real.exp cρ * (retainedLebesgue N * (retainedLebesgue N * B)) := by
    refine (norm_lobattoInterpolateC_le_pow_mul hN hab _ (M := retainedLebesgue N *
      (retainedLebesgue N * B)) (fun y hy => ?_) hz).trans ?_
    · exact (norm_lobattoInterpolate_le_harmonic hN hab hy _).trans
        (mul_le_mul_of_nonneg_left hg hΛ.le)
    · exact mul_le_mul_of_nonneg_right
        (rhoJ_pow_le_exp_of_le hc0 (Nat.succ_pos N) (Nat.le_succ N)) (by positivity)
  have hs := retainedC_ellipse_norm_sinh_le hm hρ1 hρ2 h3 i hz
  unfold retainedCPiece
  rw [norm_smul]
  calc _ ≤ (Real.exp 1 * ‖z - (s : ℂ)‖) *
        (Real.exp cρ * (retainedLebesgue N * (retainedLebesgue N * B))) :=
        mul_le_mul hs hI (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The same bound in terms of `h`: `‖(𝒰f)(z)‖ ≤ 3e e^{c_ρ} Λ² B h` on `E_{ρ_J}(I_ι)`. -/
theorem norm_retainedCPiece_rhoJ_le_h (h3 : 3 * h ≤ 1) {cρ : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2)
    (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPiece hN s x v i z‖ ≤
      3 * Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 * B * h := by
  have h1 := norm_retainedCPiece_rhoJ_le (hN := hN) hm v h3 hc0 hc2 i hB hz
  have h2 := retainedC_ellipse_norm_sub_le_h hm (one_le_rhoJ hc0 (N + 1))
    (retainedC_rhoJ_le_two hN hc2) i hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  refine h1.trans ?_
  have : 0 ≤ Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 * B := by positivity
  nlinarith

/-- **Narrow-ellipse derivative bound** (`eq:picard-narrow-operators`, second line, complex part):
for `z ∈ E_{ρ_J}(I_ι)` the complex extension is differentiable at `z` with derivative of norm at most
`e e^{c_ρ} Λ² (1 + 30e(N+1)(N+2)) B` (including the points of the real subinterval and, on the real
axis, the two one-sided values at shared endpoints are obtained from the two adjacent
subintervals). -/
theorem exists_hasDerivAt_retainedCPiece_rhoJ_norm_le (h3 : 3 * h ≤ 1) {cρ : ℝ} (hc0 : 0 ≤ cρ)
    (hc2 : cρ ≤ 2) (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ∃ d : V, HasDerivAt (retainedCPiece hN s x v i) d z ∧
      ‖d‖ ≤ retainedCDerivConstant N cρ * B := by
  have hρ1 := one_le_rhoJ hc0 (N + 1)
  have hρ2 := retainedC_rhoJ_le_two hN hc2
  have hab := retainedMesh_lt hm i
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hg := norm_retainedNormalizedNodes_le hN hm v i hB
  have hρN : rhoJ cρ (N + 1) ^ N ≤ Real.exp cρ :=
    rhoJ_pow_le_exp_of_le hc0 (Nat.succ_pos N) (Nat.le_succ N)
  refine ⟨_, hasDerivAt_retainedCPiece hN s x v i z, ?_⟩
  have hw0 : 0 < x i.succ - x i.castSucc := sub_pos.mpr hab
  -- the two interpolant bounds
  have hI : ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x v i) z‖ ≤
      Real.exp cρ * (retainedLebesgue N * (retainedLebesgue N * B)) := by
    refine (norm_lobattoInterpolateC_le_pow_mul hN hab _ (M := retainedLebesgue N *
      (retainedLebesgue N * B)) (fun y hy => ?_) hz).trans ?_
    · exact (norm_lobattoInterpolate_le_harmonic hN hab hy _).trans
        (mul_le_mul_of_nonneg_left hg hΛ.le)
    · exact mul_le_mul_of_nonneg_right hρN (by positivity)
  set K : ℝ := 4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  set X : ℝ := retainedLebesgue N * (retainedLebesgue N * B) with hX
  have hX0 : 0 ≤ X := by positivity
  have hD : ‖chebyshevReconstructDerivC (x i.castSucc) (x i.succ)
      (lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i)) z‖ ≤
      Real.exp cρ * (K / (x i.succ - x i.castSucc) * X) := by
    refine (norm_chebyshevReconstructDerivC_lobatto_le hN hab
      (retainedNormalizedNodes hN s x v i) hz).trans ?_
    have h1 : K / (x i.succ - x i.castSucc) * (retainedLebesgue N *
        ‖retainedNormalizedNodes hN s x v i‖) ≤ K / (x i.succ - x i.castSucc) * X :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hΛ.le) (by positivity)
    exact mul_le_mul hρN h1 (by positivity) (Real.exp_pos _).le
  have hsw := retainedC_ellipse_norm_sinh_le_width hm hρ1 hρ2 h3 i hz
  have hch := retainedC_norm_cosh_le_exp_one (w := z - (s : ℂ))
    (by linarith [retainedC_ellipse_norm_sub_le_h hm hρ1 hρ2 i hz])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have e1 : ‖Complex.cosh (z - (s : ℂ))‖ *
      ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x v i) z‖ ≤
      Real.exp 1 * (Real.exp cρ * X) := mul_le_mul hch hI (norm_nonneg _) (Real.exp_pos 1).le
  have e2 : ‖Complex.sinh (z - (s : ℂ))‖ *
      ‖chebyshevReconstructDerivC (x i.castSucc) (x i.succ)
        (lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i)) z‖ ≤
      ((15 / 2) * Real.exp 1 * (x i.succ - x i.castSucc)) *
        (Real.exp cρ * (K / (x i.succ - x i.castSucc) * X)) :=
    mul_le_mul hsw hD (norm_nonneg _) (by positivity)
  have e3 : ((15 / 2) * Real.exp 1 * (x i.succ - x i.castSucc)) *
        (Real.exp cρ * (K / (x i.succ - x i.castSucc) * X)) =
      (15 / 2) * Real.exp 1 * Real.exp cρ * K * X := by
    field_simp
  have e4 : retainedCDerivConstant N cρ * B =
      Real.exp 1 * (Real.exp cρ * X) + (15 / 2) * Real.exp 1 * Real.exp cρ * K * X := by
    unfold retainedCDerivConstant
    rw [hX, hK]; ring
  rw [e4]
  linarith

end Narrow

end SqrtDiffusion.Predictor
