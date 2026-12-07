import SqrtDiffusion.Predictor.PartialIntegration
import SqrtDiffusion.Predictor.Retained.Bounds

/-!
# Retained nested operator: bounds with the log-free partial integration

`Retained/Bounds.lean` bounds the inner integral `G(u) = ∫_{x_0}^u ℐ_J f` through the pointwise
Lebesgue constant, which gives `‖g‖_nodes ≤ Λ B` for the normalized integral `g = G/ω` and hence `Λ²`
in the operator bounds (`Λ = retainedLebesgue N = 4 + 2 H_N`).  The manuscript instead uses the
partial-integration estimate `eq:partial-integration` and obtains
`‖g‖_nodes ≲ ‖f‖_nodes` (`eq:picard-nodal-integral-bound`), so that only the single Lebesgue factor
of the outer interpolation `ℐ_{J,I_ι}` remains (`log(J+1)` in `eq:picard-real-operator` and
`eq:picard-narrow-operators`, and no logarithm in the bound on `ω_{u_+}𝒱f`).

This file proves exactly these manuscript statements, with explicit constants, from
`norm_integratedLobatto_le_two_mul` (`PartialIntegration`):

* `norm_retainedInnerIntegral_le_two_mul`: `‖G(u)‖ ≤ 2 B (x_{ι+1} - x_0)` for `u ∈ I_ι`;
* `norm_retainedNormalizedNodes_le_four_mul`: `‖g‖_nodes ≤ 4 B` (`eq:picard-nodal-integral-bound`);
* `norm_retainedCorrection_le_logFree`: `‖(𝒰 f)(u)‖ ≤ 4 Λ e^h B (u - s)`;
* `norm_retainedPieceDeriv_le_logFree`: derivative bound with `4 e^h Λ (1 + 20e(N+1)(N+2))`;
* `norm_retainedScaledCoefficient_rhoJ_le_logFree`: `‖𝒱f‖ ≤ 8 C_* e^{c_ρ} J B`, no `Λ`.

No existing file is modified; the statements of `Retained/Bounds.lean` are unchanged.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

section Bounds

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → E)

include hm

/-- **Log-free inner integral bound.** If `‖v k‖ ≤ B` for the subintervals `k ≤ ι`, then
`‖∫_{x_0}^u ℐ_J f‖ ≤ 2 B (x_{ι+1} - x_0)` for `u ∈ I_ι`: each completed subinterval and the final
(partial) subinterval contributes at most `2 B` times its width
(`norm_integratedLobatto_le_two_mul`), with no Lebesgue factor. -/
theorem norm_retainedInnerIntegral_le_two_mul (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedInnerIntegral hN x v u‖ ≤ 2 * B * (x i.succ - x 0) := by
  rw [retainedInnerIntegral_on_panel hm v i hu]
  have hterm : ∀ k : Fin M, ‖(if k < i then
      integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) (x k.succ) -
        integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)
          (x k.castSucc) else 0)‖ ≤
      if k < i then 2 * B * (x k.succ - x k.castSucc) else 0 := by
    intro k
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte, integratedLobatto_self, sub_zero]
      have hab := retainedMesh_lt hm k
      have := norm_integratedLobatto_le_two_mul_of_le hN hab
        (⟨hab.le, le_rfl⟩ : x k.succ ∈ Icc (x k.castSucc) (x k.succ)) (v k) (hB k hk.le)
      linarith
    · simp [hk]
  have hpre : ‖primitivePrefix x
      (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ ≤
      2 * B * (x i.castSucc - x 0) := by
    unfold primitivePrefix
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    have hs := retained_sum_ite_lt_succ_sub (E := ℝ) x i
    refine le_of_eq ?_
    calc (∑ k : Fin M, if k < i then 2 * B * (x k.succ - x k.castSucc) else 0)
        = 2 * B * ∑ k : Fin M, (if k < i then x k.succ - x k.castSucc else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      _ = 2 * B * (x i.castSucc - x 0) := by rw [hs]
  have hlast : ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ ≤
      2 * B * (x i.succ - x i.castSucc) := by
    have := norm_integratedLobatto_le_two_mul_of_le hN (retainedMesh_lt hm i) hu (v i)
      (hB i le_rfl)
    linarith
  calc _ ≤ ‖primitivePrefix x
        (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ +
        ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ :=
        norm_add_le _ _
    _ ≤ 2 * B * (x i.castSucc - x 0) + 2 * B * (x i.succ - x i.castSucc) := add_le_add hpre hlast
    _ = _ := by ring

/-- **`eq:picard-nodal-integral-bound`, log-free**: the nodal values of the normalized integral
`g = ω^{-1} ∫_{x_0}^· ℐ_J f` satisfy `‖g‖_nodes ≤ 4 B`, where `‖v k‖ ≤ B` for `k ≤ ι`.  (The estimate
`Retained/Bounds.lean` has `Λ B`.) -/
theorem norm_retainedNormalizedNodes_le_four_mul (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedNormalizedNodes hN s x v i‖ ≤ 4 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hu := retainedNode_mem (hN := hN) hm i j
  have hs := s_lt_retainedNode (hN := hN) hm i j
  have hsin : 0 < Real.sinh (retainedNode hN x i j - s) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr hs)
  have hG := norm_retainedInnerIntegral_le_two_mul hN hm v i hB hu
  have hx0s : s ≤ x 0 := hm.start_lt.le
  have hle := retained_self_le_sinh (sub_nonneg.mpr hs.le)
  have hgrow := hm.grow i
  have hxi : x i.castSucc ≤ retainedNode hN x i j := hu.1
  simp only [retainedNormalizedNodes]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), inv_mul_le_iff₀ hsin]
  refine hG.trans ?_
  have h1 : x i.succ - x 0 ≤ 2 * Real.sinh (retainedNode hN x i j - s) := by linarith
  calc 2 * B * (x i.succ - x 0) ≤ 2 * B * (2 * Real.sinh (retainedNode hN x i j - s)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- Bound for the piece on `I_ι`: `‖ω_u ℐ_{J,I_ι}g(u)‖ ≤ sinh(u-s) Λ (4 B)`. -/
theorem norm_retainedPiece_le_logFree (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedPiece hN s x v i u‖ ≤
      Real.sinh (u - s) * (retainedLebesgue N * (4 * B)) := by
  have hs : 0 ≤ Real.sinh (u - s) :=
    Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr (retainedMesh_s_le hm hu))
  unfold retainedPiece
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ?_ hs
  refine (norm_lobattoInterpolate_le_harmonic hN (retainedMesh_lt hm i) hu _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le_four_mul hN hm v i hB)
    (retainedLebesgue_pos N).le

/-- The constant of the log-free real nodal bound: `4 Λ e^h` (single Lebesgue factor, as in
`eq:picard-real-operator`; `retainedOperatorConstant` has `Λ² e^h`). -/
def retainedOperatorConstantLogFree (N : ℕ) (h : ℝ) : ℝ :=
  4 * retainedLebesgue N * Real.exp h

omit hm in
theorem retainedOperatorConstantLogFree_nonneg (N : ℕ) (h : ℝ) :
    0 ≤ retainedOperatorConstantLogFree N h := by
  unfold retainedOperatorConstantLogFree
  have := retainedLebesgue_pos N
  positivity

/-- **Real nodal bound on a subinterval, log-free in the inner integral** (`eq:picard-real-operator`):
if `‖v k‖ ≤ B` for the subintervals `k ≤ ι`, then for `u ∈ I_ι`,
`‖(𝒰 f)(u)‖ ≤ 4 Λ e^h B (u - s)`. -/
theorem norm_retainedCorrection_le_logFree_of_mem (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstantLogFree N h * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hus : 0 ≤ u - s := sub_nonneg.mpr (retainedMesh_s_le hm hu)
  rw [retainedCorrection_on_panel hm v i hu]
  refine (norm_retainedPiece_le_logFree hN hm v i hB hu).trans ?_
  have h1 := retained_sinh_le_mul_exp hus
  have h2 : Real.exp (u - s) ≤ Real.exp h := Real.exp_le_exp.mpr (retainedMesh_sub_le hm hu)
  have h3 : Real.sinh (u - s) ≤ (u - s) * Real.exp h :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hus)
  unfold retainedOperatorConstantLogFree
  have h4 : 0 ≤ retainedLebesgue N * (4 * B) := by positivity
  calc Real.sinh (u - s) * (retainedLebesgue N * (4 * B))
      ≤ (u - s) * Real.exp h * (retainedLebesgue N * (4 * B)) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

/-- **Real nodal bound** (`eq:picard-real-operator`): for all `u ∈ [s, s+h]`,
`‖(𝒰 f)(u)‖ ≤ 4 Λ e^h ‖f‖_nodes (u - s)`, with `Λ = 4 + 2 H_N ≤ 6 + 2 log N`. -/
theorem norm_retainedCorrection_le_logFree {B : ℝ} (hB : ∀ k : Fin M, ‖v k‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstantLogFree N h * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hm.pos⟩)
  by_cases hs : u ≤ x 0
  · rw [retainedCorrection_of_le_startup hm v hs, norm_zero]
    have := retainedOperatorConstantLogFree_nonneg N h
    have : 0 ≤ u - s := sub_nonneg.mpr hu.1
    positivity
  · have hmem : u ∈ Icc (x 0) (x (Fin.last M)) :=
      ⟨(not_le.mp hs).le, by rw [hm.last_eq]; exact hu.2⟩
    obtain ⟨i, hi⟩ := retained_exists_mem_chain_interval hm.pos hm.strictMono.monotone hmem
    exact norm_retainedCorrection_le_logFree_of_mem hN hm v i (fun k _ => hB k) hi

/-- The log-free real nodal bound in the supremum form `‖𝒰f‖_{[s,s+h]} ≤ 4 Λ e^h h ‖f‖_nodes`. -/
theorem norm_retainedCorrection_le_logFree_mul_h {B : ℝ} (hB : ∀ k : Fin M, ‖v k‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstantLogFree N h * B * h := by
  refine (norm_retainedCorrection_le_logFree hN hm v hB hu).trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hm.pos⟩)
  have := retainedOperatorConstantLogFree_nonneg N h
  exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)

/-- The constant of the log-free derivative bound: `4 e^h Λ (1 + 20e(N+1)(N+2))` (one factor `Λ`;
`retainedDerivConstant` has `Λ²`). -/
def retainedDerivConstantLogFree (N : ℕ) (h : ℝ) : ℝ :=
  4 * Real.exp h * retainedLebesgue N *
    (1 + 20 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)))

omit hm in
theorem retainedDerivConstantLogFree_nonneg (N : ℕ) (h : ℝ) :
    0 ≤ retainedDerivConstantLogFree N h := by
  unfold retainedDerivConstantLogFree
  have := retainedLebesgue_pos N
  positivity

omit hm in
/-- `retainedDerivConstantLogFree ≤ 364 e^h Λ (N+1)²` for `N ≥ 1`: the `J² log` scaling. -/
theorem retainedDerivConstantLogFree_le {N : ℕ} (hN : 0 < N) (h : ℝ) :
    retainedDerivConstantLogFree N h ≤ 364 * Real.exp h * retainedLebesgue N * ((N : ℝ) + 1) ^ 2 := by
  have h0 := retainedDerivConstant_le hN h
  have hΛ := retainedLebesgue_pos N
  have hrel : retainedDerivConstantLogFree N h * retainedLebesgue N =
      4 * retainedDerivConstant N h := by
    unfold retainedDerivConstantLogFree retainedDerivConstant; ring
  have hle : retainedDerivConstantLogFree N h * retainedLebesgue N ≤
      4 * (91 * Real.exp h * retainedLebesgue N ^ 2 * ((N : ℝ) + 1) ^ 2) := by
    rw [hrel]; linarith
  have : retainedDerivConstantLogFree N h * retainedLebesgue N ≤
      (364 * Real.exp h * retainedLebesgue N * ((N : ℝ) + 1) ^ 2) * retainedLebesgue N := by
    nlinarith
  exact le_of_mul_le_mul_right this hΛ

/-- **Derivative bound on a subinterval** (`eq:picard-narrow-operators`, real part), log-free in
the inner integral: if `‖v k‖ ≤ B` for `k ≤ ι` and `u ∈ I_ι`, then
`‖(𝒰 f)'(u)‖ ≤ 4 e^h Λ (1 + 20e(N+1)(N+2)) B`. -/
theorem norm_retainedPieceDeriv_le_logFree (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedPieceDeriv hN s x v i u‖ ≤ retainedDerivConstantLogFree N h * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hus : 0 ≤ u - s := sub_nonneg.mpr (retainedMesh_s_le hm hu)
  have hw : 0 < x i.succ - x i.castSucc := sub_pos.mpr (retainedMesh_lt hm i)
  have hg := norm_retainedNormalizedNodes_le_four_mul hN hm v i hB
  have hexp : Real.exp (u - s) ≤ Real.exp h := Real.exp_le_exp.mpr (retainedMesh_sub_le hm hu)
  have hcosh : Real.cosh (u - s) ≤ Real.exp h := (retained_cosh_le_exp hus).trans hexp
  have hsinh : Real.sinh (u - s) ≤ 5 * (x i.succ - x i.castSucc) * Real.exp h := by
    have h1 := retained_sinh_le_mul_exp hus
    have h2 : u - s ≤ 5 * (x i.succ - x i.castSucc) := by
      have := hm.grow i
      have := hm.width i
      linarith [hu.2]
    calc Real.sinh (u - s) ≤ (u - s) * Real.exp (u - s) := h1
      _ ≤ (5 * (x i.succ - x i.castSucc)) * Real.exp h := by
        have := Real.exp_pos (u - s)
        exact mul_le_mul h2 hexp (by positivity) (by positivity)
  have hI := (norm_lobattoInterpolate_le_harmonic hN (retainedMesh_lt hm i) hu
    (retainedNormalizedNodes hN s x v i)).trans
    (mul_le_mul_of_nonneg_left hg hΛ.le)
  have hD := (norm_retainedLobattoDeriv_le hN (retainedMesh_lt hm i) hu
    (retainedNormalizedNodes hN s x v i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hΛ.le)
      (by positivity : 0 ≤ 4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) /
        (x i.succ - x i.castSucc)))
  set X := retainedLebesgue N * (4 * B) with hX
  have hX0 : 0 ≤ X := by positivity
  set K := 4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  unfold retainedPieceDeriv
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.cosh_pos _).le, abs_of_nonneg
      (Real.sinh_nonneg_iff.mpr hus)]
  have e1 : Real.cosh (u - s) * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc)
      (x i.succ) (retainedNormalizedNodes hN s x v i) u‖ ≤ Real.exp h * X :=
    mul_le_mul hcosh hI (norm_nonneg _) (Real.exp_pos h).le
  have e2 : Real.sinh (u - s) * ‖retainedLobattoDeriv hN (x i.castSucc) (x i.succ)
      (retainedNormalizedNodes hN s x v i) u‖ ≤ 5 * Real.exp h * K * X := by
    calc _ ≤ (5 * (x i.succ - x i.castSucc) * Real.exp h) * (K / (x i.succ - x i.castSucc) * X) :=
          mul_le_mul hsinh hD (norm_nonneg _) (by positivity)
      _ = 5 * Real.exp h * K * X := by field_simp
  have : retainedDerivConstantLogFree N h * B = Real.exp h * X + 5 * Real.exp h * K * X := by
    unfold retainedDerivConstantLogFree
    rw [hX, hK]; ring
  rw [this]
  linarith

/-- The derivative of the nested operator on a closed subinterval, as an existence statement
(both one-sided values at a shared breakpoint are covered by the two adjacent subintervals):
the within-`I_ι` derivative exists everywhere on `I_ι` and has norm at most
`4 e^h Λ (1 + 20e(N+1)(N+2)) B`. -/
theorem exists_hasDerivWithinAt_retainedCorrection_norm_le_logFree (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ∃ d : E, HasDerivWithinAt (retainedCorrection hN s x v) d (Icc (x i.castSucc) (x i.succ)) u ∧
      ‖d‖ ≤ retainedDerivConstantLogFree N h * B :=
  ⟨_, hasDerivWithinAt_retainedCorrection hm v i hu,
    norm_retainedPieceDeriv_le_logFree hN hm v i hB hu⟩

/-- **Coefficient bound, log-free** (`eq:picard-narrow-operators`, third line, without `ω_{u_+}`):
for the narrow ellipse `ρ_J = 1 + c_ρ/J`, `‖𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 8 C_* e^{c_ρ} J B` where
`‖v k‖ ≤ B` for `k ≤ ι` (no Lebesgue factor, as in the manuscript's `J ‖f‖_nodes`). -/
theorem norm_retainedScaledCoefficient_rhoJ_le_logFree (i : Fin M) (r : Fin (N + 1))
    {Cstar cρ B : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedScaledCoefficient hN s x v Cstar (rhoJ cρ (N + 1)) i r‖ ≤
      8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hρ1 := one_le_rhoJ hc (N + 1)
  have hJ : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : rhoJ cρ (N + 1) ^ (r : ℕ) ≤ Real.exp cρ :=
    rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (Nat.lt_succ_iff.mp r.isLt |>.trans (Nat.le_succ N))
  have hcoef := (norm_lobattoChebyshevCoefficient_le_two hN
    (retainedNormalizedNodes hN s x v i) r).trans
    (mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le_four_mul hN hm v i hB)
      (by norm_num : (0 : ℝ) ≤ 2))
  unfold retainedScaledCoefficient retainedCoefficient
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Cstar * ((N + 1 : ℕ) : ℝ) * rhoJ cρ (N + 1) ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i) r‖
      ≤ Cstar * ((N + 1 : ℕ) : ℝ) * Real.exp cρ * (2 * (4 * B)) := by
        apply mul_le_mul _ hcoef (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- `ω_{u_+} 𝒱f`: `‖ω_{u_+} 𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 8 C_* e^{c_ρ} J |ω_{u_+}| B`
(`|ω_{u_+} 𝒱f| ≲ J h ‖f‖_nodes` when `ω_{u_+} = sinh 3h ≲ h`, without logarithm). -/
theorem norm_omega_smul_retainedScaledCoefficient_le_logFree (i : Fin M) (r : Fin (N + 1))
    {Cstar cρ B ωp : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖ωp • retainedScaledCoefficient hN s x v Cstar (rhoJ cρ (N + 1)) i r‖ ≤
      |ωp| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm v i r hC hc hB) (abs_nonneg _)

/-- **Coefficient bound for a generic `ρ ≥ 1`** (covers `ρ_* = 1.04`), arbitrary nodal data:
`‖𝒱_{ι,r}^{(ρ)} f‖ ≤ 8 C_* ρ^N J B`. -/
theorem norm_retainedScaledCoefficient_le_pow_logFree (i : Fin M) (r : Fin (N + 1))
    {Cstar ρ B : ℝ} (hC : 0 ≤ Cstar) (hρ : 1 ≤ ρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedScaledCoefficient hN s x v Cstar ρ i r‖ ≤
      8 * Cstar * ρ ^ N * ((N + 1 : ℕ) : ℝ) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hρ0 : 0 ≤ ρ := by linarith
  have hpow : ρ ^ (r : ℕ) ≤ ρ ^ N := pow_le_pow_right₀ hρ (Nat.lt_succ_iff.mp r.isLt)
  have hcoef := (norm_lobattoChebyshevCoefficient_le_two hN
    (retainedNormalizedNodes hN s x v i) r).trans
    (mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le_four_mul hN hm v i hB)
      (by norm_num : (0 : ℝ) ≤ 2))
  unfold retainedScaledCoefficient retainedCoefficient
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i) r‖
      ≤ Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ N * (2 * (4 * B)) := by
        apply mul_le_mul _ hcoef (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

end Bounds

end SqrtDiffusion.Predictor
