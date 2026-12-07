import SqrtDiffusion.Predictor.AnalyticInterpolationError
import SqrtDiffusion.Predictor.LebesgueConstant
import SqrtDiffusion.Predictor.LobattoEllipse
import SqrtDiffusion.Predictor.Mesh
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Residual validation (`lem:residual-validation`)

Deterministic layer of the residual test of the approximate-score construction
(manuscript Appendix "Residual validation", `lem:residual-validation`).

The candidate `Z^P : ℝ → V` and the posterior mean field `m : ℝ → V → V` are abstract
(the retained nested-operator candidate of `eq:approximate-picard-update` is not defined in
Lean).  Interpolation subintervals `I_ι = [a ι, b ι]` carry `J_val` Chebyshev–Lobatto
validation nodes `lobattoNode J_val _ (a ι) (b ι) j`; the residual of the piece `ι` is
`d - m t (Z^P t)` for every one-sided derivative `d` of `Z^P` within `I_ι` at `t`, so both
one-sided values at a shared endpoint are covered by the two adjacent pieces.

The interpolation mechanism between the nodes is as in the manuscript proof:

* the residual (analytic on the Bernstein ellipse `E_ρ(I_ι)`) is approximated by a polynomial of
  degree `k = ⌊(J_val - 1)/12⌋` with error `ε_int = 2V/((ρ-1)ρ^k)`
  (`exists_polynomial_approx_of_analytic`);
* a polynomial of degree `k` with `12 k ≤ N`, `N = J_val - 1`, is normed by the `N + 1`
  Chebyshev–Lobatto nodes with constant `2` (`norm_vectorPolynomial_le_two_mul_of_nodes`).  The
  manuscript cites Vianello's norming inequality with degree `⌊(J_val-1)/4⌋`; here it is proved
  from Bernstein's inequality on the ellipse and Cauchy's estimate, which changes only the
  absolute constants (`/12` instead of `/4`).
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-! ### The Lobatto angle parametrisation of a panel -/

/-- The complex panel point with Lobatto angle `θ`: `a + (b - a)/2 · (1 - cos θ)`.  For real
`θ ∈ [0, π]` it sweeps `[a, b]`, and `θ = jπ/N` is the Lobatto node `u_j`. -/
def lobattoPanelPoint (a b : ℝ) (θ : ℂ) : ℂ :=
  (a : ℂ) + ((b - a : ℝ) : ℂ) / 2 * (1 - Complex.cos θ)

theorem panelCoordinateC_lobattoPanelPoint {a b : ℝ} (hab : a < b) (θ : ℂ) :
    panelCoordinateC a b (lobattoPanelPoint a b θ) = -Complex.cos θ := by
  have hd : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  unfold panelCoordinateC lobattoPanelPoint
  field_simp
  ring

theorem lobattoPanelPoint_ofReal (a b θ : ℝ) :
    lobattoPanelPoint a b (θ : ℂ) = ((a + (b - a) / 2 * (1 - Real.cos θ) : ℝ) : ℂ) := by
  unfold lobattoPanelPoint
  push_cast
  rfl

/-- `-cos θ` lies in the Bernstein ellipse of parameter `e^{|Im θ|}`. -/
theorem neg_cos_mem_bernsteinEllipse (θ : ℂ) :
    -Complex.cos θ ∈ bernsteinEllipse (Real.exp |θ.im|) := by
  set w : ℂ := -Complex.exp (θ * Complex.I) with hw
  have hinv : w⁻¹ = -Complex.exp (-θ * Complex.I) := by
    rw [hw, inv_neg, ← Complex.exp_neg, neg_mul]
  have hj : joukowski w = -Complex.cos θ := by
    rw [joukowski, hinv, hw, Complex.cos]
    ring
  have hn : ‖w‖ = Real.exp (-θ.im) := by
    rw [hw, norm_neg, Complex.norm_exp]
    simp
  rcases le_total θ.im 0 with h | h
  · refine ⟨w, ⟨?_, ?_⟩, hj⟩
    · rw [hn]; exact Real.one_le_exp (by linarith)
    · rw [hn, abs_of_nonpos h]
  · refine ⟨w⁻¹, ⟨?_, ?_⟩, by rw [joukowski_inv, hj]⟩
    · rw [norm_inv, hn, ← Real.exp_neg, neg_neg]; exact Real.one_le_exp h
    · rw [norm_inv, hn, ← Real.exp_neg, neg_neg, abs_of_nonneg h]

theorem lobattoPanelPoint_mem_panelEllipse {a b : ℝ} (hab : a < b) (θ : ℂ) :
    lobattoPanelPoint a b θ ∈ panelEllipse a b (Real.exp |θ.im|) := by
  rw [mem_panelEllipse_iff hab, panelCoordinateC_lobattoPanelPoint hab]
  exact neg_cos_mem_bernsteinEllipse θ

section Norming

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The real evaluation `vectorPolynomialEval` is the restriction of the complex one. -/
theorem vectorPolynomialEvalC_ofReal {n : ℕ} (c : Fin (n + 1) → V) (t : ℝ) :
    vectorPolynomialEvalC c (t : ℂ) = vectorPolynomialEval c t := by
  unfold vectorPolynomialEvalC vectorPolynomialEval
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.coe_smul, Complex.ofReal_pow]

theorem differentiable_vectorPolynomialEvalC_lobattoPanelPoint {n : ℕ} (c : Fin (n + 1) → V)
    (a b : ℝ) :
    Differentiable ℂ (fun θ : ℂ => vectorPolynomialEvalC c (lobattoPanelPoint a b θ)) := by
  unfold vectorPolynomialEvalC lobattoPanelPoint
  fun_prop

/-- Growth of the polynomial in the Lobatto angle: if `‖P‖ ≤ M` on the real panel then
`‖P(pt θ)‖ ≤ e^{k |Im θ|} M`. -/
theorem norm_vectorPolynomialEvalC_lobattoPanelPoint_le {k : ℕ} (c : Fin (k + 1) → V) {a b : ℝ}
    (hab : a < b) {M : ℝ}
    (hM : ∀ x : ℝ, x ∈ Icc a b → ‖vectorPolynomialEval c x‖ ≤ M) (θ : ℂ) :
    ‖vectorPolynomialEvalC c (lobattoPanelPoint a b θ)‖ ≤ Real.exp (k * |θ.im|) * M := by
  have h := bernstein_inequality_vectorPolynomial hab c
    (fun x hx => by rw [vectorPolynomialEvalC_ofReal]; exact hM x hx)
    (lobattoPanelPoint_mem_panelEllipse hab θ)
  rwa [← Real.exp_nat_mul] at h

/-- **Bernstein–Cauchy Lipschitz bound** in the Lobatto angle: along real angles,
`‖P(pt θ₁) - P(pt θ₂)‖ ≤ e · k · M · |θ₁ - θ₂|`. -/
theorem norm_sub_vectorPolynomialEvalC_lobattoPanelPoint_le {k : ℕ} (c : Fin (k + 1) → V)
    {a b : ℝ} (hab : a < b) {M : ℝ}
    (hM : ∀ x : ℝ, x ∈ Icc a b → ‖vectorPolynomialEval c x‖ ≤ M) (θ₁ θ₂ : ℝ) :
    ‖vectorPolynomialEvalC c (lobattoPanelPoint a b (θ₁ : ℂ)) -
        vectorPolynomialEvalC c (lobattoPanelPoint a b (θ₂ : ℂ))‖ ≤
      Real.exp 1 * k * M * |θ₁ - θ₂| := by
  set G : ℂ → V := fun θ => vectorPolynomialEvalC c (lobattoPanelPoint a b θ) with hG
  have hGd : Differentiable ℂ G := differentiable_vectorPolynomialEvalC_lobattoPanelPoint c a b
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h0 : ∀ θ : ℂ, G θ = c 0 := by
      intro θ
      simp [hG, vectorPolynomialEvalC]
    change ‖G (θ₁ : ℂ) - G (θ₂ : ℂ)‖ ≤ _
    rw [h0, h0]
    simp
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hderiv : ∀ θ : ℝ, ‖deriv G (θ : ℂ)‖ ≤ Real.exp 1 * k * M := by
      intro θ
      have hr : (0 : ℝ) < 1 / k := by positivity
      have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (θ : ℂ))
        (R := 1 / k) (C := Real.exp 1 * M) hr hGd.diffContOnCl (fun z hz => by
          have him : |z.im| ≤ 1 / k := by
            have h1 : |z.im| ≤ ‖z - (θ : ℂ)‖ := by
              have := Complex.abs_im_le_norm (z - (θ : ℂ))
              simpa using this
            have h2 : ‖z - (θ : ℂ)‖ = 1 / k := by
              rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hz
            linarith
          refine (norm_vectorPolynomialEvalC_lobattoPanelPoint_le c hab hM z).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ hM0
          refine Real.exp_le_exp.mpr ?_
          calc (k : ℝ) * |z.im| ≤ k * (1 / k) := by gcongr
            _ = 1 := by field_simp)
      calc ‖deriv G (θ : ℂ)‖ ≤ Real.exp 1 * M / (1 / k) := hC
        _ = Real.exp 1 * k * M := by field_simp
    have hderivAt : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => G (x : ℂ)) (deriv G (θ : ℂ)) θ := fun θ =>
      by
        have h := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) θ
          (hGd.differentiableAt.hasDerivAt (x := (θ : ℂ))) (Complex.ofRealCLM.hasDerivAt (x := θ))
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one,
          one_smul] at h
        exact h
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => G (x : ℂ)) (f' := fun x : ℝ => deriv G (x : ℂ))
      (fun x _ => (hderivAt x).hasDerivWithinAt) (fun x _ => hderiv x) (mem_univ θ₂)
      (mem_univ θ₁)
    simpa [Real.norm_eq_abs] using this

/-- Every point of the panel `[a, b]` is `pt θ` for a real `θ ∈ [0, π]`. -/
theorem exists_angle_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ θ : ℝ, θ ∈ Icc 0 Real.pi ∧ a + (b - a) / 2 * (1 - Real.cos θ) = t := by
  have hba : 0 < b - a := sub_pos.2 hab
  set y : ℝ := 1 - 2 * (t - a) / (b - a) with hy
  have hy1 : y ≤ 1 := by
    rw [hy]; have : 0 ≤ 2 * (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    linarith
  have hy2 : -1 ≤ y := by
    rw [hy]
    have : 2 * (t - a) / (b - a) ≤ 2 := by
      rw [div_le_iff₀ hba]; linarith [ht.2]
    linarith
  refine ⟨Real.arccos y, ⟨Real.arccos_nonneg y, Real.arccos_le_pi y⟩, ?_⟩
  rw [Real.cos_arccos hy2 hy1, hy]
  field_simp
  ring

/-- **Norming inequality for the Chebyshev–Lobatto nodes** (cf. Vianello's norming inequality
used in the proof of `lem:residual-validation`): a vector polynomial of degree `k` with
`12 k ≤ N` is bounded on `[a, b]` by twice its maximum over the `N + 1` Lobatto nodes.  The proof
combines Bernstein's inequality on the ellipse (growth `e^{k |Im θ|}` in the Lobatto angle)
with Cauchy's estimate, which gives a Lipschitz constant `e k M` in `θ`, and the fact that
every angle is within `π/(2N)` of a node angle. -/
theorem norm_vectorPolynomial_le_two_mul_of_nodes {k N : ℕ} (hN : 0 < N) (hkN : 12 * k ≤ N)
    (c : Fin (k + 1) → V) {a b : ℝ} (hab : a < b) {δ : ℝ}
    (hδ : ∀ j : Fin (N + 1),
      ‖vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b j)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖vectorPolynomialEval c t‖ ≤ 2 * δ := by
  have hcont : Continuous fun t : ℝ => ‖vectorPolynomialEval c t‖ := by
    unfold vectorPolynomialEval
    fun_prop
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    hcont.continuousOn
  set M : ℝ := ‖vectorPolynomialEval c t₀‖ with hMdef
  have hM : ∀ x : ℝ, x ∈ Icc a b → ‖vectorPolynomialEval c x‖ ≤ M := fun x hx => hmax hx
  suffices hMle : M ≤ 2 * δ from fun t ht => (hM t ht).trans hMle
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨θ₀, hθ₀, hθt⟩ := exists_angle_of_mem_Icc hab ht₀
  -- nearest node angle
  set x : ℝ := θ₀ * N / Real.pi with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; exact div_nonneg (mul_nonneg hθ₀.1 hNpos.le) Real.pi_pos.le
  have hxN : x ≤ N := by
    rw [hx, div_le_iff₀ Real.pi_pos]
    nlinarith [hθ₀.2]
  set j : ℕ := ⌊x + 1 / 2⌋₊ with hjdef
  have hj1 : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hj2 : x + 1 / 2 < j + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ N + 1 / 2 := by linarith
    have : (j : ℝ) < N + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  set jj : Fin (N + 1) := ⟨j, by omega⟩ with hjj
  set θ₁ : ℝ := (j : ℝ) * Real.pi / N with hθ₁
  have hθdiff : |θ₀ - θ₁| ≤ 2 / N := by
    have h1 : θ₀ - θ₁ = Real.pi / N * (x - j) := by
      rw [hθ₁, hx]; field_simp
    have h2 : |x - j| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [h1, abs_mul, abs_of_pos (div_pos Real.pi_pos hNpos)]
    calc Real.pi / N * |x - j| ≤ 4 / N * (1 / 2) := by
          gcongr
          exact Real.pi_le_four
      _ = 2 / N := by ring
  -- the node value
  have hnode : lobattoNode (N + 1) (by omega) a b jj =
      a + (b - a) / 2 * (1 - Real.cos θ₁) := by
    unfold lobattoNode
    simp [hjj, hθ₁]
  have hG₀ : vectorPolynomialEvalC c (lobattoPanelPoint a b (θ₀ : ℂ)) =
      vectorPolynomialEval c t₀ := by
    rw [lobattoPanelPoint_ofReal, hθt, vectorPolynomialEvalC_ofReal]
  have hG₁ : vectorPolynomialEvalC c (lobattoPanelPoint a b (θ₁ : ℂ)) =
      vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b jj) := by
    rw [lobattoPanelPoint_ofReal, ← hnode, vectorPolynomialEvalC_ofReal]
  have hlip := norm_sub_vectorPolynomialEvalC_lobattoPanelPoint_le c hab hM θ₀ θ₁
  rw [hG₀, hG₁] at hlip
  have hM0 : 0 ≤ M := norm_nonneg _
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hk : (k : ℝ) * 12 ≤ N := by exact_mod_cast (by omega : k * 12 ≤ N)
  have hq : Real.exp 1 * k * |θ₀ - θ₁| ≤ 1 / 2 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc Real.exp 1 * k * |θ₀ - θ₁| ≤ 3 * k * (2 / N) := by gcongr
      _ = 6 * k / N := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hNpos]; linarith
  have hnorm := hδ jj
  have hfin : M ≤ δ + M * (1 / 2) := by
    calc M = ‖vectorPolynomialEval c t₀‖ := rfl
      _ ≤ ‖vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b jj)‖ +
          ‖vectorPolynomialEval c t₀ -
            vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b jj)‖ := by
          have := norm_add_le (vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b jj))
            (vectorPolynomialEval c t₀ -
              vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b jj))
          rwa [add_sub_cancel] at this
      _ ≤ δ + Real.exp 1 * k * M * |θ₀ - θ₁| := add_le_add hnorm hlip
      _ = δ + M * (Real.exp 1 * k * |θ₀ - θ₁|) := by ring
      _ ≤ δ + M * (1 / 2) := by gcongr
  linarith

end Norming

/-! ### Interpolation error and the sampling bound between the nodes -/

section Sampling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The degree `k = ⌊(J_val - 1)/12⌋` of the Chebyshev truncation in the proof of
`lem:residual-validation`, with `J_val = N + 1` nodes (manuscript: `⌊(J_val-1)/4⌋`; see the module
documentation for the change of constant). -/
def validationDegree (N : ℕ) : ℕ := N / 12

/-- The interpolation error `ε_int = 2 V ρ^{-k}/(ρ - 1)` of the degree-`k` polynomial
approximation on the ellipse `E_ρ(I)` (Trefethen, Theorem 8.2, as proved in
`exists_polynomial_approx_of_analytic`). -/
def validationInterpolationError (ρ Vb : ℝ) (k : ℕ) : ℝ := 2 * Vb / ((ρ - 1) * ρ ^ k)

/-- **Sampling bound between validation nodes** (`eq:val-sampling`): if `g` is analytic on
`E_ρ([a, b])` with bound `V` and `|g| ≤ δ` at the `N + 1` Lobatto nodes, then on `[a, b]`
`|g| ≤ 2 δ + 3 ε_int`, `ε_int = 2V ρ^{-k}/(ρ-1)`, `k = ⌊N/12⌋`.  The step
`|P_k(u_j)| ≤ |g(u_j)| + ε_int` and the norming inequality give `|P_k| ≤ 2(δ + ε_int)`. -/
theorem norm_le_of_analytic_of_nodes_le {N : ℕ} (hN : 0 < N) {a b ρ Vb δ : ℝ} {g : ℂ → V}
    (hab : a < b) (hρ : 1 < ρ) (hf : AnalyticOnBernsteinEllipse a b ρ Vb g)
    (hδ : ∀ j : Fin (N + 1),
      ‖g ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ)‖ ≤ δ) :
    ∀ t ∈ Icc a b, ‖g (t : ℂ)‖ ≤
      2 * δ + 3 * validationInterpolationError ρ Vb (validationDegree N) := by
  obtain ⟨c, hε0, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf (validationDegree N)
  set εi : ℝ := validationInterpolationError ρ Vb (validationDegree N) with hεi
  have hεi' : εi = 2 * Vb / ((ρ - 1) * ρ ^ validationDegree N) := rfl
  have hnodes : ∀ j : Fin (N + 1),
      ‖vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b j)‖ ≤ δ + εi := by
    intro j
    have h1 := hc _ (lobattoNode_mem (by omega) a b hab.le j)
    calc ‖vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b j)‖
        ≤ ‖g ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ)‖ +
          ‖g ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ) -
            vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b j)‖ :=
          norm_le_norm_add_norm_sub _ _
      _ ≤ δ + εi := add_le_add (hδ j) h1
  have hnorm := norm_vectorPolynomial_le_two_mul_of_nodes hN
    (by unfold validationDegree; omega) c hab hnodes
  intro t ht
  calc ‖g (t : ℂ)‖ ≤ ‖vectorPolynomialEval c t‖ + ‖g (t : ℂ) - vectorPolynomialEval c t‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ 2 * (δ + εi) + εi := add_le_add (hnorm t ht) (hc t ht)
    _ = 2 * δ + 3 * εi := by ring

end Sampling

/-! ### The narrow ellipse `ρ_J = 1 + c_ρ/J`: exponential smallness of `ε_int` -/

/-- `exp (y/2) ≤ 1 + y` for `0 ≤ y ≤ 1`. -/
theorem exp_half_le_one_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp (y / 2) ≤ 1 + y := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := y / 2) (by positivity) (by linarith)
  refine h.trans ?_
  have hpos : 0 < 1 - y / 2 := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **The grid condition makes the interpolation error at most `ε/12`.**  For
`ρ_J = 1 + c_ρ/J` (`0 < c_ρ ≤ 1`), `C_grid ≥ 48/c_ρ` and
`J_val = N + 1 ≥ C_grid J log(2 + C_grid J V/ε)` (the first condition of `eq:val-grid`),
`ε_int = 2V ρ_J^{-k}/(ρ_J - 1) ≤ ε/12` with `k = ⌊N/12⌋`. -/
theorem validationInterpolationError_le {N J : ℕ} (hJ : 0 < J) {cρ Cg ε Vb : ℝ}
    (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1) (hε : 0 < ε) (hVb : 0 ≤ Vb) (hCg : 48 / cρ ≤ Cg)
    (hgrid : Cg * J * Real.log (2 + Cg * J * Vb / ε) ≤ N + 1) :
    validationInterpolationError (rhoJ cρ J) Vb (validationDegree N) ≤ ε / 12 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  set y : ℝ := cρ / J with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hJpos]; linarith
  have hρ1 : rhoJ cρ J - 1 = y := by unfold rhoJ; rw [hy]; ring
  have hCgcρ : 48 ≤ Cg * cρ := by
    have := mul_le_mul_of_nonneg_right hCg hcρ.le
    rwa [div_mul_cancel₀ _ hcρ.ne'] at this
  have hCg0 : 0 < Cg := by
    have : 0 < 48 / cρ := by positivity
    linarith
  set k : ℕ := validationDegree N with hk
  -- q = 2 + Cg J V / ε ≥ 2
  set q : ℝ := 2 + Cg * J * Vb / ε with hq
  have hq0 : 0 ≤ Cg * J * Vb / ε := by positivity
  have hq2 : 2 ≤ q := by rw [hq]; linarith
  have hqpos : 0 < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  -- lower bound for k
  have hkN : (N : ℝ) ≤ 12 * k + 11 := by
    have : N ≤ 12 * k + 11 := by rw [hk, validationDegree]; omega
    exact_mod_cast this
  -- ρ^k ≥ exp (k y / 2)
  have hρk : Real.exp (k * (y / 2)) ≤ rhoJ cρ J ^ k := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
    have := exp_half_le_one_add hy0.le hy1
    have hr : rhoJ cρ J = 1 + y := by unfold rhoJ; rw [hy]
    rw [hr]; exact this
  -- exponent lower bound: k y / 2 ≥ 2 log q - 1/2
  have hexp : 2 * Real.log q - 1 / 2 ≤ k * (y / 2) := by
    have h1 : Cg * J * Real.log q ≤ N + 1 := by
      refine le_trans ?_ hgrid
      rfl
    have h2 : (12 : ℝ) * k ≥ Cg * J * Real.log q - 12 := by linarith
    have h3 : (k : ℝ) * (y / 2) = (12 * k) * (cρ / (24 * J)) := by
      rw [hy]; field_simp; ring
    rw [h3]
    have h4 : (12 * k) * (cρ / (24 * J)) ≥ (Cg * J * Real.log q - 12) * (cρ / (24 * J)) := by
      gcongr
    have h5 : (Cg * J * Real.log q - 12) * (cρ / (24 * J)) =
        Cg * cρ * Real.log q / 24 - cρ / (2 * J) := by
      field_simp; ring
    have h6 : Cg * cρ * Real.log q / 24 ≥ 2 * Real.log q := by
      have := mul_le_mul_of_nonneg_right hCgcρ hlogq
      linarith
    have h7 : cρ / (2 * J) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- exp (2 log q - 1/2) ≥ q^2 / 2
  have hexp2 : q ^ 2 / 2 ≤ Real.exp (k * (y / 2)) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hexp)
    have h2 : Real.exp (2 * Real.log q) = q ^ 2 := by
      rw [show 2 * Real.log q = Real.log q + Real.log q by ring, Real.exp_add,
        Real.exp_log hqpos]
      ring
    have h3 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    rw [sub_eq_add_neg, Real.exp_add, h2]
    have : 0 ≤ q ^ 2 := by positivity
    nlinarith
  have hρkq : q ≤ rhoJ cρ J ^ k := by
    have : q ≤ q ^ 2 / 2 := by nlinarith
    linarith
  -- conclude
  unfold validationInterpolationError
  rw [hρ1]
  have hρkpos : 0 < rhoJ cρ J ^ k := lt_of_lt_of_le hqpos hρkq
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hyJ : y * J = cρ := by rw [hy]; field_simp
  have h1 : ε * (y * q) ≤ ε * (y * rhoJ cρ J ^ k) := by gcongr
  have h2 : ε * (y * q) ≥ ε * (y * (Cg * J * Vb / ε)) := by gcongr; linarith
  have h3 : ε * (y * (Cg * J * Vb / ε)) = Cg * cρ * Vb := by
    rw [← hyJ]; field_simp
  have h4 : 48 * Vb ≤ Cg * cρ * Vb := mul_le_mul_of_nonneg_right hCgcρ hVb
  nlinarith


/-! ### The Lebesgue constant of the acceptance rule -/

theorem one_le_eleven_mul_log {N : ℕ} (hN : 0 < N) : 1 ≤ 11 * Real.log ((N : ℝ) + 1) := by
  have h2 : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := Real.log_two_gt_d9
  linarith

/-- **The Lebesgue bound `eq:val-lebesgue` with the absolute constant `C_L = 11`**:
the Lebesgue function of the `N + 1 = J_val` Chebyshev–Lobatto nodes is at most
`11 log J_val` (from `lagrangeFactor_lobatto_le_log`, `6 + 2 log N`, using `log J_val ≥ log 2`). -/
theorem lagrangeFactor_lobatto_le_eleven_mul_log {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {u : ℝ} (hu : u ∈ Icc a b) :
    lagrangeFactor (lobattoNode (N + 1) (by omega) a b) u ≤ 11 * Real.log ((N : ℝ) + 1) := by
  have h := lagrangeFactor_lobatto_le_log hN hab hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log N ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNpos (by linarith)
  have h2 : Real.log 2 ≤ Real.log ((N : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h3 := Real.log_two_gt_d9
  nlinarith

/-- The same bound for the actual interpolation operator `ℐ_{J_val, I}` on arbitrary nodal data
(`eq:val-lebesgue` with `C_L = 11`). -/
theorem norm_lobattoInterpolate_le_eleven_mul_log {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ∈ Icc a b)
    (v : Fin (N + 1) → E) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u‖ ≤
      11 * Real.log ((N : ℝ) + 1) * ‖v‖ :=
  (norm_vectorInterpolate_le _ v u).trans
    (mul_le_mul_of_nonneg_right (lagrangeFactor_lobatto_le_eleven_mul_log hN hab hu)
      (norm_nonneg _))

/-! ### The residual test, soundness and completeness -/

section Test

variable {V : Type*} [NormedAddCommGroup V]

/-- **Acceptance rule of the residual test** (Appendix "Residual validation"): with the computed
nodal residuals `R̂_{ι,j} = dZ ι j - m̂_{ι,j}` (`dZ ι j` the one-sided derivative of the candidate
at the `j`-th of the `J_val = N + 1` validation nodes of `I_ι`, `m̂_{ι,j}` the posterior mean estimate
there), accept iff `S = max |R̂_{ι,j}| ≤ κ ε` with `κ = 1/(8 C_L log J_val)`. -/
def ResidualTestAccepts {ι : Type*} (CL ε : ℝ) (N : ℕ) (dZ mhat : ι → Fin (N + 1) → V) : Prop :=
  ∀ i j, ‖dZ i j - mhat i j‖ ≤ ε / (8 * CL * Real.log ((N : ℝ) + 1))

end Test

section Validation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Completeness of the residual test** (second implication of `lem:residual-validation`):
small exact residual at the validation nodes, and estimates of accuracy `ε_est ≤ ε/(C log J_val)`
with `C ≥ 16 C_L`, force acceptance.  No analyticity is needed. -/
theorem residual_validation_complete {ι : Type*} {N : ℕ} (hN : 0 < N) {CL Cest ε εest : ℝ}
    (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((N : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ ε / (Cest * Real.log ((N : ℝ) + 1)))
    (a b : ι → ℝ) (Zp : ℝ → V) (mfield : ℝ → V → V)
    (dZ mhat : ι → Fin (N + 1) → V)
    (hdZ : ∀ i j, HasDerivWithinAt Zp (dZ i j) (Icc (a i) (b i))
      (lobattoNode (N + 1) (by omega) (a i) (b i) j))
    (hmhat : ∀ i j, ‖mhat i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
      (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ ≤ εest)
    (hnodes : ∀ i j, ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i))
        (lobattoNode (N + 1) (by omega) (a i) (b i) j) →
      ‖d - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
        (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ ≤
          ε / (Cest * Real.log ((N : ℝ) + 1))) :
    ResidualTestAccepts CL ε N dZ mhat := by
  intro i j
  have hL : 0 < Real.log ((N : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hCLpos : 0 < CL := lt_of_not_ge fun h => by nlinarith
  have hε : ε / (Cest * Real.log ((N : ℝ) + 1)) * 2 ≤
      ε / (8 * CL * Real.log ((N : ℝ) + 1)) := by
    have h16 : 16 * CL * Real.log ((N : ℝ) + 1) ≤ Cest * Real.log ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hCest hL.le
    have hpos : 0 < 16 * CL * Real.log ((N : ℝ) + 1) := by positivity
    have h1 : ε / (Cest * Real.log ((N : ℝ) + 1)) ≤ ε / (16 * CL * Real.log ((N : ℝ) + 1)) :=
      div_le_div_of_nonneg_left hε.le hpos h16
    calc ε / (Cest * Real.log ((N : ℝ) + 1)) * 2
        ≤ ε / (16 * CL * Real.log ((N : ℝ) + 1)) * 2 := by gcongr
      _ = ε / (8 * CL * Real.log ((N : ℝ) + 1)) := by field_simp; ring
  calc ‖dZ i j - mhat i j‖
      = ‖(dZ i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
          (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))) -
        (mhat i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
          (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j)))‖ := by congr 1; abel
    _ ≤ ‖dZ i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
          (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ +
        ‖mhat i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
          (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ := norm_sub_le _ _
    _ ≤ ε / (Cest * Real.log ((N : ℝ) + 1)) + ε / (Cest * Real.log ((N : ℝ) + 1)) :=
        add_le_add (hnodes i j _ (hdZ i j)) (hmhat i j |>.trans hest)
    _ ≤ _ := by linarith

variable [CompleteSpace V]

/-- **Soundness of the residual test** (first implication of `lem:residual-validation`, with the
quantitative conclusion `5ε/8`).  Pieces `I_ι = [a ι, b ι]` carry the candidate's one-sided
derivatives; hypothesis (a) is the analytic extension `g_ι` of the residual of piece `ι` to
`E_{ρ_J}(I_ι)` with `ρ_J = rhoJ cρ J = 1 + c_ρ/J` and bound `V`; (b) is `hmhat`; (d) is `hgrid`
and `hest`.  The constants are explicit: `0 < c_ρ ≤ 1`, `C_grid ≥ 48/c_ρ`, `C_est ≥ 16 C_L`,
`1 ≤ C_L log J_val` (satisfied by `C_L = 11`, `one_le_eleven_mul_log`). -/
theorem residual_validation_sound {ι : Type*} {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {cρ Cgrid CL Cest ε Vb εest : ℝ} (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1) (hε : 0 < ε)
    (hVb : 0 ≤ Vb) (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((N : ℝ) + 1))
    (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * J * Real.log (2 + Cgrid * J * Vb / ε) ≤ (N : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((N : ℝ) + 1)))
    (a b : ι → ℝ) (hab : ∀ i, a i < b i) (Zp : ℝ → V) (mfield : ℝ → V → V)
    (hanal : ∀ i, ∃ g : ℂ → V,
      (∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
        g (t : ℂ) = d - mfield t (Zp t)) ∧
      AnalyticOnBernsteinEllipse (a i) (b i) (rhoJ cρ J) Vb g)
    (dZ mhat : ι → Fin (N + 1) → V)
    (hdZ : ∀ i j, HasDerivWithinAt Zp (dZ i j) (Icc (a i) (b i))
      (lobattoNode (N + 1) (by omega) (a i) (b i) j))
    (hmhat : ∀ i j, ‖mhat i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
      (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ ≤ εest)
    (haccept : ResidualTestAccepts CL ε N dZ mhat) :
    ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
      ‖d - mfield t (Zp t)‖ ≤ 5 / 8 * ε := by
  intro i t ht d hd
  obtain ⟨g, hg, hAn⟩ := hanal i
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hρ : 1 < rhoJ cρ J := by
    unfold rhoJ
    have : 0 < cρ / J := by positivity
    linarith
  have hL : 0 < Real.log ((N : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hCLpos : 0 < CL := lt_of_not_ge fun h => by nlinarith
  have hnode : ∀ j : Fin (N + 1),
      ‖g ((lobattoNode (N + 1) (by omega) (a i) (b i) j : ℝ) : ℂ)‖ ≤
        ε / (8 * CL * Real.log ((N : ℝ) + 1)) + εest := by
    intro j
    have hjmem := lobattoNode_mem (by omega : 2 ≤ N + 1) (a i) (b i) (hab i).le j
    rw [hg _ hjmem _ (hdZ i j)]
    calc ‖dZ i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
          (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖
        = ‖(dZ i j - mhat i j) + (mhat i j - mfield
            (lobattoNode (N + 1) (by omega) (a i) (b i) j)
            (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j)))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (haccept i j) (hmhat i j))
  have hsample := norm_le_of_analytic_of_nodes_le hN (hab i) hρ hAn hnode t ht
  have hint := validationInterpolationError_le (N := N) hJ hcρ hcρ1 hε hVb hCg hgrid
  have hΛ : 1 ≤ 8 * CL * Real.log ((N : ℝ) + 1) := by nlinarith
  have h1 : ε / (8 * CL * Real.log ((N : ℝ) + 1)) ≤ ε / 8 := by
    have : ε / (8 * CL * Real.log ((N : ℝ) + 1)) ≤ ε / 8 := by
      refine div_le_div_of_nonneg_left hε.le (by norm_num) ?_
      nlinarith
    exact this
  have h2 : εest ≤ ε / 16 := by
    refine hest.trans ?_
    refine div_le_div_of_nonneg_left hε.le (by norm_num) ?_
    have : 16 * CL * Real.log ((N : ℝ) + 1) ≤ Cest * Real.log ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hCest hL.le
    nlinarith
  rw [← hg t ht d hd]
  have := hsample
  linarith

/-- **Lemma `lem:residual-validation`** (Residual validation), deterministic form, for an abstract
candidate `Zp` on `[s, s + h]`.

Hypotheses, as in the manuscript: (a) `Zp` is continuous on `[s, s+h]`, and on every interpolation
subinterval `I_ι` the residual admits an analytic extension to `E_{ρ_J}(I_ι)` bounded by `V`
(`hanal`); (b) the nodal estimates `|m̂_j - m_{u_j}(Z^P(u_j))| ≤ ε_est` (`hmhat`); (c) the
residual on the startup interval `[s, s+τ₀]` is at most `ε` (`hstart`); (d) the node count and the
estimates satisfy `eq:val-grid` with explicit constants (`hgrid`, `hest`).  The interpolation
subintervals cover `[s + τ₀, s + h]` (`hcover`).

Conclusion: (i) acceptance of the residual test implies the residual is at most `ε` on every
interpolation subinterval and for every one-sided derivative, and that
`|d - m_t(Z^P(t))| ≤ ε` wherever `Z^P` has a derivative `d` at `t ∈ [s, s+h]`; (ii) small exact
residual at the validation nodes (`≤ ε/(C_est log J_val)`) implies acceptance. -/
theorem residual_validation_lemma {ι : Type*} {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {cρ Cgrid CL Cest ε Vb εest s h τ₀ : ℝ} (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1) (hε : 0 < ε)
    (hVb : 0 ≤ Vb) (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((N : ℝ) + 1))
    (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * J * Real.log (2 + Cgrid * J * Vb / ε) ≤ (N : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((N : ℝ) + 1)))
    (a b : ι → ℝ) (hab : ∀ i, a i < b i) (Zp : ℝ → V) (mfield : ℝ → V → V)
    (_hcont : ContinuousOn Zp (Icc s (s + h)))
    (hcover : Icc (s + τ₀) (s + h) ⊆ ⋃ i, Icc (a i) (b i))
    (hanal : ∀ i, ∃ g : ℂ → V,
      (∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
        g (t : ℂ) = d - mfield t (Zp t)) ∧
      AnalyticOnBernsteinEllipse (a i) (b i) (rhoJ cρ J) Vb g)
    (hstart : ∀ t ∈ Icc s (s + τ₀), ∀ d : V, HasDerivWithinAt Zp d (Icc s (s + τ₀)) t →
      ‖d - mfield t (Zp t)‖ ≤ ε)
    (dZ mhat : ι → Fin (N + 1) → V)
    (hdZ : ∀ i j, HasDerivWithinAt Zp (dZ i j) (Icc (a i) (b i))
      (lobattoNode (N + 1) (by omega) (a i) (b i) j))
    (hmhat : ∀ i j, ‖mhat i j - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
      (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ ≤ εest) :
    (ResidualTestAccepts CL ε N dZ mhat →
      (∀ i, ∀ t ∈ Icc (a i) (b i), ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i)) t →
        ‖d - mfield t (Zp t)‖ ≤ ε) ∧
      (∀ t ∈ Icc s (s + h), ∀ d : V, HasDerivAt Zp d t → ‖d - mfield t (Zp t)‖ ≤ ε)) ∧
    ((∀ i j, ∀ d : V, HasDerivWithinAt Zp d (Icc (a i) (b i))
        (lobattoNode (N + 1) (by omega) (a i) (b i) j) →
      ‖d - mfield (lobattoNode (N + 1) (by omega) (a i) (b i) j)
        (Zp (lobattoNode (N + 1) (by omega) (a i) (b i) j))‖ ≤
          ε / (Cest * Real.log ((N : ℝ) + 1))) →
      ResidualTestAccepts CL ε N dZ mhat) := by
  refine ⟨fun haccept => ?_, fun hnodes => ?_⟩
  · have hpiece := residual_validation_sound hN hJ hcρ hcρ1 hε hVb hCg hCL hCest hgrid hest a b
      hab Zp mfield hanal dZ mhat hdZ hmhat haccept
    have hpiece' : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ d : V,
        HasDerivWithinAt Zp d (Icc (a i) (b i)) t → ‖d - mfield t (Zp t)‖ ≤ ε :=
      fun i t ht d hd => (hpiece i t ht d hd).trans (by linarith)
    refine ⟨hpiece', fun t ht d hd => ?_⟩
    by_cases hts : t ≤ s + τ₀
    · exact hstart t ⟨ht.1, hts⟩ d (hd.hasDerivWithinAt)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨(not_le.mp hts).le, ht.2⟩)
      exact hpiece' i t hi d hd.hasDerivWithinAt
  · exact residual_validation_complete hN hε hCL hCest hest a b Zp mfield dZ mhat hdZ hmhat hnodes

/-- **Soundness on the actual direct coarse mesh** (`directCoarseEndpoint`, `directCoarsePanel`,
`directCoarseStartupInterval`): the hypothesis that the interpolation subintervals cover
`[s + τ₀, s + h]` is discharged by `iUnion_directCoarsePanel`, and `τ₀ = directCoarseStartup`.
The candidate `Zp` and the field `mfield` remain abstract; the retained approximate-score
candidate is not defined in Lean. -/
theorem residual_validation_sound_directCoarseMesh {Jm N J : ℕ} (hJm : 2 ≤ Jm) (hN : 0 < N)
    (hJ : 0 < J) {cρ Cgrid CL Cest ε Vb εest s h : ℝ} (hh : 0 < h) (hcρ : 0 < cρ)
    (hcρ1 : cρ ≤ 1) (hε : 0 < ε) (hVb : 0 ≤ Vb) (hCg : 48 / cρ ≤ Cgrid)
    (hCL : 1 ≤ CL * Real.log ((N : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * J * Real.log (2 + Cgrid * J * Vb / ε) ≤ (N : ℝ) + 1)
    (hest : εest ≤ ε / (Cest * Real.log ((N : ℝ) + 1)))
    (Zp : ℝ → V) (mfield : ℝ → V → V) (hcont : ContinuousOn Zp (Icc s (s + h)))
    (hanal : ∀ i : Fin Jm, ∃ g : ℂ → V,
      (∀ t ∈ directCoarsePanel Jm s h i, ∀ d : V, HasDerivWithinAt Zp d
        (directCoarsePanel Jm s h i) t → g (t : ℂ) = d - mfield t (Zp t)) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint Jm s h i.castSucc)
        (directCoarseEndpoint Jm s h i.succ) (rhoJ cρ J) Vb g)
    (hstart : ∀ t ∈ directCoarseStartupInterval Jm s h, ∀ d : V,
      HasDerivWithinAt Zp d (directCoarseStartupInterval Jm s h) t → ‖d - mfield t (Zp t)‖ ≤ ε)
    (dZ mhat : Fin Jm → Fin (N + 1) → V)
    (hdZ : ∀ i j, HasDerivWithinAt Zp (dZ i j) (directCoarsePanel Jm s h i)
      (lobattoNode (N + 1) (by omega) (directCoarseEndpoint Jm s h i.castSucc)
        (directCoarseEndpoint Jm s h i.succ) j))
    (hmhat : ∀ i j, ‖mhat i j - mfield (lobattoNode (N + 1) (by omega)
        (directCoarseEndpoint Jm s h i.castSucc) (directCoarseEndpoint Jm s h i.succ) j)
      (Zp (lobattoNode (N + 1) (by omega) (directCoarseEndpoint Jm s h i.castSucc)
        (directCoarseEndpoint Jm s h i.succ) j))‖ ≤ εest)
    (haccept : ResidualTestAccepts CL ε N dZ mhat) :
    (∀ i : Fin Jm, ∀ t ∈ directCoarsePanel Jm s h i, ∀ d : V,
      HasDerivWithinAt Zp d (directCoarsePanel Jm s h i) t → ‖d - mfield t (Zp t)‖ ≤ ε) ∧
    (∀ t ∈ Icc s (s + h), ∀ d : V, HasDerivAt Zp d t → ‖d - mfield t (Zp t)‖ ≤ ε) := by
  have hcover : Icc (s + directCoarseStartup Jm h) (s + h) ⊆
      ⋃ i : Fin Jm, Icc (directCoarseEndpoint Jm s h i.castSucc)
        (directCoarseEndpoint Jm s h i.succ) := by
    rw [← iUnion_directCoarsePanel hJm s hh]
    exact fun x hx => hx
  exact (residual_validation_lemma (ι := Fin Jm) hN hJ hcρ hcρ1 hε hVb hCg hCL hCest hgrid hest
    (fun i => directCoarseEndpoint Jm s h i.castSucc) (fun i => directCoarseEndpoint Jm s h i.succ)
    (fun i => sub_pos.mp (directCoarsePanel_width_pos Jm s hh i)) Zp mfield hcont hcover hanal
    hstart dZ mhat hdZ hmhat).1 haccept

end Validation

end SqrtDiffusion.Predictor
