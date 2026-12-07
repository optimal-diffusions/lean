import SqrtDiffusion.Predictor.LobattoEllipse
import SqrtDiffusion.Predictor.EllipseGrowth
import SqrtDiffusion.Predictor.LebesgueConstant
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A Markov-type derivative bound for the Lobatto interpolant

The derivative bound `‖∂_u𝒰f‖ ≲ J² log(J+1)‖f‖_nodes` of `lem:picard-contraction`(a) uses
Markov's inequality for the interpolant `ℐ_{J,I_ι}g` on the subinterval `I_ι`
(manuscript: "first apply Markov's inequality to `ℐ_{J,I_ι}g` on `I_ι`").
Markov's inequality is not available in the pinned Mathlib. Here it is replaced by an elementary
substitute with an explicit constant: Bernstein's inequality on the narrow ellipse `E_{ρ_J}`
(`bernstein_inequality_panel`), plus Cauchy's estimate on a disc about a real point contained in
that ellipse.  For a polynomial of degree at most `n` bounded by `M` on `[a, b]` and `ρ > 1`,

`|q'(x)| ≤ ρ^n M / ((b-a)(ρ-1)²/(4ρ))`,   `x ∈ [a, b]`,

and with `ρ = 1 + 1/(N+1)`, `n = N`, this is `4e (N+1)(N+2) M/(b-a)`.
The classical Markov constant is `2n²/(b-a)`, so this is a constant-factor weaker, `J²`-scaling,
elementary replacement.  Vector-valued data are handled by Hahn–Banach duality.
-/

noncomputable section

open Set Polynomial

namespace SqrtDiffusion.Predictor

/-- The Lebesgue-type constant used throughout the retained construction:
`4 + 2 H_N` (`norm_lobattoInterpolate_le_harmonic`), with `H_N` the harmonic number.  By
`harmonic_le_one_add_log` it is at most `6 + 2 log N`; the sharp constant is `(2/π) log N + 1`. -/
def retainedLebesgue (N : ℕ) : ℝ := 4 + 2 * (harmonic N : ℝ)

theorem retained_harmonic_nonneg (N : ℕ) : (0 : ℝ) ≤ (harmonic N : ℝ) := by
  have : (0 : ℚ) ≤ harmonic N := Finset.sum_nonneg fun i _ => by positivity
  exact_mod_cast this

theorem retainedLebesgue_pos (N : ℕ) : 0 < retainedLebesgue N := by
  have := retained_harmonic_nonneg N
  unfold retainedLebesgue; linarith

theorem one_le_retainedLebesgue (N : ℕ) : 1 ≤ retainedLebesgue N := by
  have := retained_harmonic_nonneg N
  unfold retainedLebesgue; linarith

/-- `4 + 2 H_N ≤ 6 + 2 log N`. -/
theorem retainedLebesgue_le_log (N : ℕ) :
    retainedLebesgue N ≤ 6 + 2 * Real.log N := by
  have := harmonic_le_one_add_log N
  unfold retainedLebesgue
  linarith

/-- The derivative of the Lobatto interpolant of the nodal data `v` on `[a, b]`:
`∑_j ℓ_j'(u) v_j`. -/
def retainedLobattoDeriv {N : ℕ} (hN : 0 < N) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : ℝ) (v : Fin (N + 1) → E) (u : ℝ) : E :=
  ∑ j, ((Lagrange.basis Finset.univ (lobattoNode (N + 1) (by omega) a b) j).derivative.eval u) •
    v j

section Real

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem retained_hasDerivAt_lobattoInterpolate (hN : 0 < N) (a b : ℝ) (v : Fin (N + 1) → E)
    (u : ℝ) :
    HasDerivAt (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v)
      (retainedLobattoDeriv hN a b v u) u := by
  unfold lobattoInterpolate vectorInterpolate lagrangeWeight retainedLobattoDeriv
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((Lagrange.basis Finset.univ (lobattoNode (N + 1) (by omega) a b) j).hasDerivAt u).smul_const
      (v j)

theorem retainedLobattoDeriv_sub (hN : 0 < N) (a b : ℝ) (v w : Fin (N + 1) → E) (u : ℝ) :
    retainedLobattoDeriv hN a b (v - w) u =
      retainedLobattoDeriv hN a b v u - retainedLobattoDeriv hN a b w u := by
  simp [retainedLobattoDeriv, smul_sub, Finset.sum_sub_distrib]

end Real

/-! ### Cauchy estimate on a disc inside the ellipse -/

/-- A closed disc about a point `x ∈ [a, b]` of radius `(b-a)(ρ-1)²/(4ρ)` lies in `E_ρ([a,b])`. -/
theorem retained_closedBall_subset_panelEllipse {a b : ℝ} (hab : a < b) {ρ : ℝ} (hρ : 1 ≤ ρ) {x : ℝ}
    (hx : x ∈ Icc a b) :
    Metric.closedBall (x : ℂ) ((b - a) * (ρ - 1) ^ 2 / (4 * ρ)) ⊆ panelEllipse a b ρ := by
  intro z hz
  rw [mem_panelEllipse_iff_foci hab hρ]
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖(x : ℂ) - a‖ = x - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx.1)]
  have h2 : ‖(x : ℂ) - b‖ = b - x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  have ha : ‖z - a‖ ≤ ‖z - x‖ + (x - a) := by
    calc ‖z - a‖ = ‖(z - x) + ((x : ℂ) - a)‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖(x : ℂ) - a‖ := norm_add_le _ _
      _ = _ := by rw [h1]
  have hb : ‖z - b‖ ≤ ‖z - x‖ + (b - x) := by
    calc ‖z - b‖ = ‖(z - x) + ((x : ℂ) - b)‖ := by ring_nf
      _ ≤ ‖z - x‖ + ‖(x : ℂ) - b‖ := norm_add_le _ _
      _ = _ := by rw [h2]
  have hρ0 : 0 < ρ := by linarith
  have hkey : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
  have : (b - a) * (ρ + ρ⁻¹) / 2 = (b - a) + (b - a) * (ρ - 1) ^ 2 / (2 * ρ) := by
    have : (ρ + ρ⁻¹) = 2 + (ρ - 1) ^ 2 / ρ := by linarith
    rw [this]; field_simp
  rw [this]
  have hR : 2 * ((b - a) * (ρ - 1) ^ 2 / (4 * ρ)) = (b - a) * (ρ - 1) ^ 2 / (2 * ρ) := by
    field_simp; ring
  linarith

/-- **Markov-type inequality** (elementary substitute): a complex polynomial of degree at most
`n`, bounded by `M` on `[a, b]`, has `‖q'(x)‖ ≤ ρ^n M / R`, `R = (b-a)(ρ-1)²/(4ρ)`, at every
`x ∈ [a, b]`, for every `ρ > 1`. -/
theorem retained_norm_derivative_eval_le_markov {a b : ℝ} (hab : a < b) {n : ℕ} {q : Polynomial ℂ}
    (hq : q.natDegree ≤ n) {M : ℝ} (hM : ∀ y : ℝ, y ∈ Icc a b → ‖q.eval (y : ℂ)‖ ≤ M) {ρ : ℝ}
    (hρ : 1 < ρ) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖q.derivative.eval (x : ℂ)‖ ≤ ρ ^ n * M / ((b - a) * (ρ - 1) ^ 2 / (4 * ρ)) := by
  have hR : 0 < (b - a) * (ρ - 1) ^ 2 / (4 * ρ) := by
    have : 0 < ρ - 1 := by linarith
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  have hsub := retained_closedBall_subset_panelEllipse hab hρ.le hx
  have hdiff : DiffContOnCl ℂ (fun z => q.eval z)
      (Metric.ball (x : ℂ) ((b - a) * (ρ - 1) ^ 2 / (4 * ρ))) :=
    (Polynomial.differentiable q).diffContOnCl
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdiff
    (C := ρ ^ n * M) (fun z hz =>
      bernstein_inequality_panel hab hq hM (hsub (Metric.sphere_subset_closedBall hz)))
  simpa [Polynomial.deriv] using this

/-- Real-polynomial form of the Markov-type inequality. -/
theorem retained_abs_derivative_eval_le_markov_real {a b : ℝ} (hab : a < b) {n : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ n) {M : ℝ} (hM : ∀ y : ℝ, y ∈ Icc a b → |p.eval y| ≤ M) {ρ : ℝ}
    (hρ : 1 < ρ) {x : ℝ} (hx : x ∈ Icc a b) :
    |p.derivative.eval x| ≤ ρ ^ n * M / ((b - a) * (ρ - 1) ^ 2 / (4 * ρ)) := by
  have hev : ∀ y : ℝ, (p.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((p.eval y : ℝ) : ℂ) := by
    intro y
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) y
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree ≤ n :=
    (Polynomial.natDegree_map_le).trans hp
  have := retained_norm_derivative_eval_le_markov hab hdeg (M := M) (fun y hy => by
    rw [hev, Complex.norm_real, Real.norm_eq_abs]; exact hM y hy) hρ hx
  rw [Polynomial.derivative_map, hev', Complex.norm_real, Real.norm_eq_abs] at this
  exact this
where
  hev' : ∀ y : ℝ, (p.derivative.map (algebraMap ℝ ℂ)).eval (y : ℂ) =
      ((p.derivative.eval y : ℝ) : ℂ) := by
    intro y
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) y

section Vector

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem retainedMarkovRadius_eq {a b : ℝ} (N : ℕ) :
    (b - a) * (rhoJ 1 (N + 1) - 1) ^ 2 / (4 * rhoJ 1 (N + 1)) =
      (b - a) / (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) := by
  unfold rhoJ
  push_cast
  have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((N : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **Markov-type bound for the actual Lobatto interpolant** (elementary substitute for
Markov's inequality in the proof of `eq:picard-narrow-operators`): for `u ∈ [a, b]` and
arbitrary nodal data `v`,
`‖(ℐ v)'(u)‖ ≤ 4e (N+1)(N+2)/(b-a) · (4 + 2H_N) ‖v‖`. -/
theorem norm_retainedLobattoDeriv_le (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ}
    (hu : u ∈ Icc a b) (v : Fin (N + 1) → E) :
    ‖retainedLobattoDeriv hN a b v u‖ ≤
      4 * Real.exp 1 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) / (b - a) *
        (retainedLebesgue N * ‖v‖) := by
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
  have hM : ∀ y : ℝ, y ∈ Icc a b → |p.eval y| ≤ retainedLebesgue N * ‖v‖ := by
    intro y hy
    rw [hpe]
    calc |ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)|
        = ‖ℓ (lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v y‖ :=
          mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg _)
      _ ≤ retainedLebesgue N * ‖v‖ := by
          rw [one_mul]; exact norm_lobattoInterpolate_le_harmonic hN hab hy v
  have hρ1 : 1 < rhoJ 1 (N + 1) := by
    unfold rhoJ; have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hmk := retained_abs_derivative_eval_le_markov_real hab hpdeg hM hρ1 hu
  rw [hderiv, retainedMarkovRadius_eq] at hmk
  have hpow : rhoJ 1 (N + 1) ^ N ≤ Real.exp 1 :=
    rhoJ_pow_le_exp_of_le zero_le_one (Nat.succ_pos N) (Nat.le_succ N)
  have hM0 : 0 ≤ retainedLebesgue N * ‖v‖ := mul_nonneg (retainedLebesgue_pos N).le (norm_nonneg _)
  have hq : 0 < 4 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hℓ' : ℓ D = ‖D‖ := by simpa using hℓ
  rw [← hℓ']
  refine (le_abs_self _).trans (hmk.trans ?_)
  rw [div_div_eq_mul_div]
  calc rhoJ 1 (N + 1) ^ N * (retainedLebesgue N * ‖v‖) * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) /
        (b - a)
      ≤ Real.exp 1 * (retainedLebesgue N * ‖v‖) * (4 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) /
        (b - a) := by gcongr
    _ = _ := by ring

end Vector

end SqrtDiffusion.Predictor
