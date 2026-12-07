import SqrtDiffusion.Predictor.Retained.Operator
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real operator bounds for the retained nested operator (`lem:picard-contraction`(a))

Explicit-constant versions of `eq:picard-narrow-operators` (real parts),
`eq:picard-real-operator` and the bound on `ω_{u_+}𝒱f`, for arbitrary nodal data `v`
bounded by `B`, with `Λ = retainedLebesgue N = 4 + 2 H_N` (`≤ 6 + 2 log N`).

*Deviations from the manuscript*:

* The log-free partial-integration estimate `eq:partial-integration`
  (`sup_{u∈I}|∫_{inf I}^u ℐ_{J,I}f| ≤ (π/2)|I| ‖f‖_nodes`) is not formalized.
  The inner integral is bounded through the pointwise Lebesgue bound, giving
  `‖g‖_nodes ≤ Λ B` instead of `‖g‖_nodes ≲ B`
  (`eq:picard-nodal-integral-bound`).  Consequently the bounds below carry `Λ²`
  where the manuscript has `log(J+1)` (and `JΛ` where it has `J`).
* Markov's inequality is replaced by the elementary Markov-type bound of `Markov.lean`
  (constant `4e(N+1)(N+2)` instead of `2N²`).
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-- The wide ellipse parameter `ρ_* = 1.04 = 26/25` of the exact-score comparison. -/
def retainedRhoStar : ℝ := 26 / 25

/-! ### Elementary hyperbolic estimates -/

theorem retained_sinh_le_mul_exp {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.exp y := by
  have h1 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
  have h2 : 1 ≤ Real.exp y := Real.one_le_exp hy
  have hexp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq]
  have h3 : Real.exp y - 1 ≤ y * Real.exp y := by
    nlinarith [Real.exp_pos y]
  nlinarith

theorem retained_cosh_le_exp {y : ℝ} (hy : 0 ≤ y) : Real.cosh y ≤ Real.exp y := by
  rw [Real.cosh_eq]
  have : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem retained_self_le_sinh {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y :=
  Real.self_le_sinh_iff.mpr hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

/-- The primitive of an interpolant bounded by `D` is bounded by `D (u - a)`. -/
theorem retained_norm_integratedLobatto_le {a b u D : ℝ} (hJ : 2 ≤ N + 1) (hab : a < b)
    (v : Fin (N + 1) → E)
    (hD : ∀ y ∈ Icc a b, ‖lobattoInterpolate hJ a b v y‖ ≤ D) (hu : u ∈ Icc a b) :
    ‖integratedLobatto hJ a b v u‖ ≤ D * (u - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := integratedLobatto hJ a b v) (f' := lobattoInterpolate hJ a b v) (C := D)
    (x := a) (y := u) (fun y _ => (hasDerivAt_integratedLobatto hJ a b v y).hasDerivWithinAt)
    hD ⟨le_rfl, hab.le⟩ hu
  rw [integratedLobatto_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    at h
  exact h

/-- The constant of the real nodal bound `eq:picard-real-operator`: `Λ² e^h`. -/
def retainedOperatorConstant (N : ℕ) (h : ℝ) : ℝ := retainedLebesgue N ^ 2 * Real.exp h

theorem retainedOperatorConstant_nonneg (N : ℕ) (h : ℝ) : 0 ≤ retainedOperatorConstant N h := by
  unfold retainedOperatorConstant
  have := retainedLebesgue_pos N
  positivity

theorem four_le_retainedLebesgue (N : ℕ) : 4 ≤ retainedLebesgue N := by
  have := retained_harmonic_nonneg N
  unfold retainedLebesgue; linarith

/-- `Λ² e^h ≥ 16` for `h ≥ 0`. -/
theorem sixteen_le_retainedOperatorConstant (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    16 ≤ retainedOperatorConstant N h := by
  unfold retainedOperatorConstant
  have h4 := four_le_retainedLebesgue N
  have h1 : 1 ≤ Real.exp h := Real.one_le_exp hh
  nlinarith

/-- The constant of the derivative bound: `e^h Λ² (1 + 20 e (N+1)(N+2))`, the `J² log²` constant
replacing `J² log(J+1)` in `eq:picard-narrow-operators`. -/
def retainedDerivConstant (N : ℕ) (h : ℝ) : ℝ :=
  Real.exp h * retainedLebesgue N ^ 2 *
    (1 + 20 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)))

theorem retainedDerivConstant_nonneg (N : ℕ) (h : ℝ) : 0 ≤ retainedDerivConstant N h := by
  unfold retainedDerivConstant
  have := retainedLebesgue_pos N
  positivity

/-- `retainedDerivConstant ≤ 91 e^h Λ² (N+1)²` for `N ≥ 1`: the `J²` scaling. -/
theorem retainedDerivConstant_le {N : ℕ} (hN : 0 < N) (h : ℝ) :
    retainedDerivConstant N h ≤ 91 * Real.exp h * retainedLebesgue N ^ 2 * ((N : ℝ) + 1) ^ 2 := by
  unfold retainedDerivConstant
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : ((N : ℝ) + 1) * ((N : ℝ) + 2) ≤ (3 / 2) * ((N : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : 20 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
      20 * 3 * ((3 / 2) * ((N : ℝ) + 1) ^ 2) := by
    have := Real.exp_pos 1
    gcongr
  have h2 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hL : 0 ≤ Real.exp h * retainedLebesgue N ^ 2 := by
    have := retainedLebesgue_pos N; positivity
  calc Real.exp h * retainedLebesgue N ^ 2 *
        (1 + 20 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)))
      ≤ Real.exp h * retainedLebesgue N ^ 2 * (91 * ((N : ℝ) + 1) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hL
        nlinarith
    _ = _ := by ring


section Bounds

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → E)

include hm

theorem retained_norm_interp_le {i : Fin M} {B : ℝ} (hB : ‖v i‖ ≤ B) {y : ℝ}
    (hy : y ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) y‖ ≤
      retainedLebesgue N * B :=
  (norm_lobattoInterpolate_le_harmonic hN (retainedMesh_lt hm i) hy (v i)).trans
    (mul_le_mul_of_nonneg_left hB (retainedLebesgue_pos N).le)

/-- **Inner integral bound**: if `‖v k‖ ≤ B` for the subintervals `k ≤ ι`, then
`‖∫_{x_0}^u ℐ_J f‖ ≤ Λ B (u - x_0)` for `u ∈ I_ι`. -/
theorem norm_retainedInnerIntegral_le (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedInnerIntegral hN x v u‖ ≤ retainedLebesgue N * B * (u - x 0) := by
  have hΛ := (retainedLebesgue_pos N).le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  rw [retainedInnerIntegral_on_panel hm v i hu]
  have hterm : ∀ k : Fin M, ‖(if k < i then
      integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) (x k.succ) -
        integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)
          (x k.castSucc) else 0)‖ ≤
      if k < i then retainedLebesgue N * B * (x k.succ - x k.castSucc) else 0 := by
    intro k
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte, integratedLobatto_self, sub_zero]
      have hab := retainedMesh_lt hm k
      exact retained_norm_integratedLobatto_le _ hab (v k)
        (fun y hy => retained_norm_interp_le hN hm v (hB k hk.le) hy) ⟨hab.le, le_rfl⟩
    · simp [hk]
  have hpre : ‖primitivePrefix x
      (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ ≤
      retainedLebesgue N * B * (x i.castSucc - x 0) := by
    unfold primitivePrefix
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    have hs := retained_sum_ite_lt_succ_sub (E := ℝ) x i
    refine le_of_eq ?_
    calc (∑ k : Fin M, if k < i then retainedLebesgue N * B * (x k.succ - x k.castSucc) else 0)
        = retainedLebesgue N * B * ∑ k : Fin M, (if k < i then x k.succ - x k.castSucc else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      _ = retainedLebesgue N * B * (x i.castSucc - x 0) := by rw [hs]
  have hlast : ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ ≤
      retainedLebesgue N * B * (u - x i.castSucc) :=
    retained_norm_integratedLobatto_le _ (retainedMesh_lt hm i) (v i)
      (fun y hy => retained_norm_interp_le hN hm v (hB i le_rfl) hy) hu
  calc _ ≤ ‖primitivePrefix x
        (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ +
        ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ :=
        norm_add_le _ _
    _ ≤ retainedLebesgue N * B * (x i.castSucc - x 0) +
        retainedLebesgue N * B * (u - x i.castSucc) := add_le_add hpre hlast
    _ = _ := by ring

/-- The nodal values of the normalized integral satisfy `‖g‖_nodes ≤ Λ B` (log-corrected form of
`eq:picard-nodal-integral-bound`). -/
theorem norm_retainedNormalizedNodes_le (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedNormalizedNodes hN s x v i‖ ≤ retainedLebesgue N * B := by
  have hΛ := (retainedLebesgue_pos N).le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hΛ hB0)).mpr fun j => ?_
  have hu := retainedNode_mem (hN := hN) hm i j
  have hs := s_lt_retainedNode (hN := hN) hm i j
  have hsin : 0 < Real.sinh (retainedNode hN x i j - s) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr hs)
  have hx0 : x 0 ≤ retainedNode hN x i j :=
    (hm.strictMono.monotone (Fin.zero_le _)).trans hu.1
  have hG := norm_retainedInnerIntegral_le hN hm v i hB hu
  have hx0s : s ≤ x 0 := hm.start_lt.le
  have hle := retained_self_le_sinh (sub_nonneg.mpr hs.le)
  simp only [retainedNormalizedNodes]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), inv_mul_le_iff₀ hsin]
  refine hG.trans ?_
  have : retainedNode hN x i j - x 0 ≤ Real.sinh (retainedNode hN x i j - s) := by linarith
  calc retainedLebesgue N * B * (retainedNode hN x i j - x 0)
      ≤ retainedLebesgue N * B * Real.sinh (retainedNode hN x i j - s) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hΛ hB0)
    _ = _ := by ring

/-- Bound for the piece on `I_ι`: `‖ω_u ℐ_{J,I_ι}g(u)‖ ≤ sinh(u-s) Λ (Λ B)`. -/
theorem norm_retainedPiece_le (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedPiece hN s x v i u‖ ≤
      Real.sinh (u - s) * (retainedLebesgue N * (retainedLebesgue N * B)) := by
  have hs : 0 ≤ Real.sinh (u - s) := by
    have : s ≤ u := by
      have := s_lt_retainedMesh hm i.castSucc
      linarith [hu.1]
    exact Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr this)
  unfold retainedPiece
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ?_ hs
  refine (norm_lobattoInterpolate_le_harmonic hN (retainedMesh_lt hm i) hu _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le hN hm v i hB)
    (retainedLebesgue_pos N).le

theorem retainedMesh_h_pos : 0 < h := by
  have h1 : x 0 ≤ x (Fin.last M) := hm.strictMono.monotone (Fin.zero_le _)
  linarith [hm.start_lt, hm.last_eq]

theorem retainedMesh_sub_le {i : Fin M} {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    u - s ≤ h := by
  have h1 : x i.succ ≤ x (Fin.last M) := hm.strictMono.monotone (Fin.le_last _)
  linarith [hm.last_eq, hu.2]

theorem retainedMesh_s_le {i : Fin M} {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) : s ≤ u := by
  have := s_lt_retainedMesh hm i.castSucc
  linarith [hu.1]

/-- **Real nodal bound on a subinterval** (`eq:picard-real-operator`, restricted form): if
`‖v k‖ ≤ B` for the subintervals `k ≤ ι`, then for `u ∈ I_ι`,
`‖(𝒰 f)(u)‖ ≤ Λ² e^h B (u - s)`. -/
theorem norm_retainedCorrection_le_of_mem (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstant N h * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hus : 0 ≤ u - s := sub_nonneg.mpr (retainedMesh_s_le hm hu)
  rw [retainedCorrection_on_panel hm v i hu]
  refine (norm_retainedPiece_le hN hm v i hB hu).trans ?_
  have h1 := retained_sinh_le_mul_exp hus
  have h2 : Real.exp (u - s) ≤ Real.exp h := Real.exp_le_exp.mpr (retainedMesh_sub_le hm hu)
  have h3 : Real.sinh (u - s) ≤ (u - s) * Real.exp h :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hus)
  unfold retainedOperatorConstant
  have h4 : 0 ≤ retainedLebesgue N * (retainedLebesgue N * B) := by positivity
  calc Real.sinh (u - s) * (retainedLebesgue N * (retainedLebesgue N * B))
      ≤ (u - s) * Real.exp h * (retainedLebesgue N * (retainedLebesgue N * B)) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

/-- **Real nodal bound** (`eq:picard-real-operator`, with `Λ² = (4+2H_N)²` in place of
`log(J+1)`): for all `u ∈ [s, s+h]`, `‖(𝒰 f)(u)‖ ≤ Λ² e^h ‖f‖_nodes (u - s)`. -/
theorem norm_retainedCorrection_le {B : ℝ} (hB : ∀ k : Fin M, ‖v k‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstant N h * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hm.pos⟩)
  by_cases hs : u ≤ x 0
  · rw [retainedCorrection_of_le_startup hm v hs, norm_zero]
    have := retainedOperatorConstant_nonneg N h
    have : 0 ≤ u - s := sub_nonneg.mpr hu.1
    positivity
  · have hmem : u ∈ Icc (x 0) (x (Fin.last M)) :=
      ⟨(not_le.mp hs).le, by rw [hm.last_eq]; exact hu.2⟩
    obtain ⟨i, hi⟩ := retained_exists_mem_chain_interval hm.pos hm.strictMono.monotone hmem
    exact norm_retainedCorrection_le_of_mem hN hm v i (fun k _ => hB k) hi

/-- **Derivative bound on a subinterval** (`eq:picard-narrow-operators`, real part): if `‖v k‖ ≤ B`
for `k ≤ ι` and `u ∈ I_ι`, then `‖(𝒰 f)'(u)‖ ≤ e^h Λ² (1 + 20e(N+1)(N+2)) B`, the derivative of the
piece `ι` (the one-sided derivative from within `I_ι`; at a shared breakpoint apply it to both
adjacent subintervals). -/
theorem norm_retainedPieceDeriv_le (i : Fin M) {B : ℝ} (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedPieceDeriv hN s x v i u‖ ≤ retainedDerivConstant N h * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hΛ := retainedLebesgue_pos N
  have hus : 0 ≤ u - s := sub_nonneg.mpr (retainedMesh_s_le hm hu)
  have hw : 0 < x i.succ - x i.castSucc := sub_pos.mpr (retainedMesh_lt hm i)
  have hg := norm_retainedNormalizedNodes_le hN hm v i hB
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
  set X := retainedLebesgue N * (retainedLebesgue N * B) with hX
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
  have : retainedDerivConstant N h * B = Real.exp h * X + 5 * Real.exp h * K * X := by
    unfold retainedDerivConstant
    rw [hX, hK]; ring
  rw [this]
  linarith

/-- **Coefficient bound** (`eq:picard-narrow-operators`, third line, without `ω_{u_+}`): for the
narrow ellipse `ρ_J = 1 + c_ρ/J`, `‖𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 2 C_* e^{c_ρ} J Λ B`, where
`‖v k‖ ≤ B` for the subintervals `k ≤ ι`.  (The manuscript has `J B` in place of `J Λ B`;
see the deviation note on `eq:partial-integration`.) -/
theorem norm_retainedScaledCoefficient_rhoJ_le (i : Fin M) (r : Fin (N + 1)) {Cstar cρ B : ℝ}
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedScaledCoefficient hN s x v Cstar (rhoJ cρ (N + 1)) i r‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * (retainedLebesgue N * B) := by
  have hΛ := retainedLebesgue_pos N
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hρ1 := one_le_rhoJ hc (N + 1)
  have hJ : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : rhoJ cρ (N + 1) ^ (r : ℕ) ≤ Real.exp cρ :=
    rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (Nat.lt_succ_iff.mp r.isLt |>.trans (Nat.le_succ N))
  have hcoef := (norm_lobattoChebyshevCoefficient_le_two hN
    (retainedNormalizedNodes hN s x v i) r).trans
    (mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le hN hm v i hB) (by norm_num :
      (0 : ℝ) ≤ 2))
  unfold retainedScaledCoefficient retainedCoefficient
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Cstar * ((N + 1 : ℕ) : ℝ) * rhoJ cρ (N + 1) ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i) r‖
      ≤ Cstar * ((N + 1 : ℕ) : ℝ) * Real.exp cρ * (2 * (retainedLebesgue N * B)) := by
        apply mul_le_mul _ hcoef (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- `ω_{u_+} 𝒱f`: `|ω_{u_+}| · ‖𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 2 C_* e^{c_ρ} J Λ |ω_{u_+}| B`
(`|ω_{u_+}𝒱f| ≲ J h ‖f‖_nodes` when `ω_{u_+} = sinh 3h ≲ h`). -/
theorem norm_omega_smul_retainedScaledCoefficient_le (i : Fin M) (r : Fin (N + 1))
    {Cstar cρ B ωp : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖ωp • retainedScaledCoefficient hN s x v Cstar (rhoJ cρ (N + 1)) i r‖ ≤
      |ωp| * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * (retainedLebesgue N * B)) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_retainedScaledCoefficient_rhoJ_le hN hm v i r hC hc hB) (abs_nonneg _)

/-- **Coefficient bound for a generic ellipse parameter `ρ ≥ 1`** (this covers `ρ_* = 1.04`): for
arbitrary nodal data `‖𝒱_{ι,r}^{(ρ)} f‖ ≤ 2 C_* ρ^N J Λ B`.  (The manuscript's `J²`-bound for `ρ_*`
is for analytic data and is not part of this real-variable layer.) -/
theorem norm_retainedScaledCoefficient_le_pow (i : Fin M) (r : Fin (N + 1)) {Cstar ρ B : ℝ}
    (hC : 0 ≤ Cstar) (hρ : 1 ≤ ρ) (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ‖retainedScaledCoefficient hN s x v Cstar ρ i r‖ ≤
      2 * Cstar * ρ ^ N * ((N + 1 : ℕ) : ℝ) * (retainedLebesgue N * B) := by
  have hΛ := retainedLebesgue_pos N
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hρ0 : 0 ≤ ρ := by linarith
  have hpow : ρ ^ (r : ℕ) ≤ ρ ^ N := pow_le_pow_right₀ hρ (Nat.lt_succ_iff.mp r.isLt)
  have hcoef := (norm_lobattoChebyshevCoefficient_le_two hN
    (retainedNormalizedNodes hN s x v i) r).trans
    (mul_le_mul_of_nonneg_left (norm_retainedNormalizedNodes_le hN hm v i hB) (by norm_num :
      (0 : ℝ) ≤ 2))
  unfold retainedScaledCoefficient retainedCoefficient
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i) r‖
      ≤ Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ N * (2 * (retainedLebesgue N * B)) := by
        apply mul_le_mul _ hcoef (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

omit hm in
theorem one_le_retainedRhoStar : 1 ≤ retainedRhoStar := by unfold retainedRhoStar; norm_num

/-- **Derivative of the nested operator on a subinterval, as an existence statement**
(`eq:picard-narrow-operators`, derivative line, real part): on the closed subinterval `I_ι` the
within-`I_ι` derivative exists at every point (both endpoints included, so both one-sided values at
a shared breakpoint are covered) and has norm at most `e^h Λ² (1 + 20e(N+1)(N+2)) B`. -/
theorem exists_hasDerivWithinAt_retainedCorrection_norm_le (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ∃ d : E, HasDerivWithinAt (retainedCorrection hN s x v) d (Icc (x i.castSucc) (x i.succ)) u ∧
      ‖d‖ ≤ retainedDerivConstant N h * B :=
  ⟨_, hasDerivWithinAt_retainedCorrection hm v i hu, norm_retainedPieceDeriv_le hN hm v i hB hu⟩

/-- Genuine left derivative at the right breakpoint `x_{ι+1}`. -/
theorem exists_hasDerivWithinAt_retainedCorrection_left_norm_le (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ∃ d : E, HasDerivWithinAt (retainedCorrection hN s x v) d (Iic (x i.succ)) (x i.succ) ∧
      ‖d‖ ≤ retainedDerivConstant N h * B :=
  ⟨_, hasDerivWithinAt_retainedCorrection_left hm v i,
    norm_retainedPieceDeriv_le hN hm v i hB ⟨(retainedMesh_lt hm i).le, le_rfl⟩⟩

/-- Genuine right derivative at the left breakpoint `x_ι`. -/
theorem exists_hasDerivWithinAt_retainedCorrection_right_norm_le (i : Fin M) {B : ℝ}
    (hB : ∀ k : Fin M, k ≤ i → ‖v k‖ ≤ B) :
    ∃ d : E, HasDerivWithinAt (retainedCorrection hN s x v) d (Ici (x i.castSucc)) (x i.castSucc) ∧
      ‖d‖ ≤ retainedDerivConstant N h * B :=
  ⟨_, hasDerivWithinAt_retainedCorrection_right hm v i,
    norm_retainedPieceDeriv_le hN hm v i hB ⟨le_rfl, (retainedMesh_lt hm i).le⟩⟩

/-- The real nodal bound in the supremum form `‖𝒰f‖_{[s,s+h]} ≤ Λ² e^h h ‖f‖_nodes`. -/
theorem norm_retainedCorrection_le_mul_h {B : ℝ} (hB : ∀ k : Fin M, ‖v k‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖retainedCorrection hN s x v u‖ ≤ retainedOperatorConstant N h * B * h := by
  refine (norm_retainedCorrection_le hN hm v hB hu).trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hm.pos⟩)
  have := retainedOperatorConstant_nonneg N h
  exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)

end Bounds

end SqrtDiffusion.Predictor
