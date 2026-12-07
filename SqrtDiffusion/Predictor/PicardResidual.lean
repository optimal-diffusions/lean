import SqrtDiffusion.Predictor.NodalErrorStability
import SqrtDiffusion.Predictor.AnalyticInterpolationError

/-!
# The final residual of the stored direct predictor (deterministic layer)

Combines, for the stored recursions `directCoarsePicard` and `directFinePicard`:

* the exact residual identity of `DirectUpdate` (`directCoarseUpdate_residual_identity`: the residual of
  the update of `previous` is the interpolation error of the centered field of `previous` plus the
  previous-versus-new field difference);
* the analytic interpolation error on a Bernstein ellipse
  (`AnalyticInterpolationError`, `eq:real-interpolation-error`);
* the Picard contraction of `DirectPicardContraction` for the field difference;
* a supplied startup estimate (the update equals the Euler curve on the startup interval).

The result is `eq:integrated-picard-residual` combined with contraction and startup
(`prop:exact-predictor-certificate`, residual part): for the candidate after `K + 1` updates,
`‖Ż^P(u) - F_u(Z^P(u))‖ ≤ (1 + 2N) · 2M/((ρ-1) ρ^N) + κ^{K+1} B₀`, `κ = Λ h L`, away from the startup
interval, and `≤ δ₀` on the startup interval.

Hypotheses the posterior modules must discharge: the analytic extensions `g_i` of the centered field of
the `K`-th iterate on the ellipses `E_ρ(I_i)` with the bound `M`; the Lipschitz bound `L`; the bound `B₀`
on the centered Euler data at the nodes; the startup residual `δ₀`. The operator bounds `Λ` are the
real nodal operator bound of the direct integral.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- `κ^{K+1} B₀ = L (Λ h L)^K (Λ B₀ h)`: the second term of the residual in the form used below. -/
theorem residual_field_term_eq (Λ h L B₀ : ℝ) (K : ℕ) :
    L * ((Λ * h * L) ^ K * (Λ * B₀ * h)) = (Λ * h * L) ^ (K + 1) * B₀ := by ring

/-- **Residual of the coarse candidate on a closed panel** (both one-sided derivatives at shared
endpoints are covered by the adjacent panels). For the candidate `Z^{[K+1]}` of `directCoarsePicard`,
with `J = N + 1`:

`‖d - F_u(Z^{[K+1]}(u))‖ ≤ (1 + 2N) · 2M/((ρ-1) ρ^N) + (Λ h L)^{K+1} B₀`

for the within-panel derivative `d`. -/
theorem directCoarsePicard_panel_residual_le {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin (N + 1) → Fin (N + 1) → V) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
        Λ * B * (u - s))
    (z m : V) (F : ℝ → V → V) {L B₀ ρ M : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples (by omega : 2 ≤ N + 1) s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (K : ℕ)
    (hLip : ∀ j, j ≤ K → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u‖)
    (hρ : 1 < ρ)
    (hg : ∀ i : Fin (N + 1), ∃ g : ℂ → V,
      (∀ t ∈ directCoarsePanel (N + 1) s h i, g (t : ℂ) = directCenteredField F s m
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F K) t) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ) ρ M g)
    (i : Fin (N + 1)) {u : ℝ} (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    ∃ d : V, HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
        (directCoarsePanel (N + 1) s h i) u ∧
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) + (Λ * h * L) ^ (K + 1) * B₀ := by
  obtain ⟨g, hg1, hf⟩ := hg i
  have hJ : 2 ≤ N + 1 := by omega
  set Z := directCoarsePicard hJ s h z m F with hZ
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  have hupd : Z (K + 1) = directCoarseUpdate hJ s h z m F (Z K) := rfl
  refine ⟨_, by rw [hupd]; exact hasDerivWithinAt_directCoarseUpdate hJ s hh z m F (Z K) i hu, ?_⟩
  rw [hupd]
  have hsub := directCoarsePanel_subset_Icc hJ s hh i hu
  -- interpolation error of the centered field of `Z K`
  have hsamples : directCoarseSamples hJ s h m F (Z K) i =
      fun j => g ((lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ) j : ℝ) : ℂ) := by
    funext j
    exact (hg1 _ (lobattoNode_mem hJ _ _ hab.le j)).symm
  have hint := norm_lobattoInterpolate_error_le_of_analytic hN hab hu hρ hf
  rw [← hsamples] at hint
  -- the field difference
  have hdiff := directCoarsePicard_diff_le hJ s hh hΛ0 hΛ z m F hL hB₀0 hB₀ K
    (fun j hj => hLip j hj.le) u hsub
  have hLK := hLip K le_rfl u hsub
  have hgu := hg1 u hu
  have hnorm : ‖F u (Z K u) - F u (Z (K + 1) u)‖ ≤ (Λ * h * L) ^ (K + 1) * B₀ := by
    rw [norm_sub_rev]
    refine hLK.trans ?_
    rw [← residual_field_term_eq]
    exact mul_le_mul_of_nonneg_left hdiff hL
  have hid : Real.exp (u - s) • m + lobattoInterpolate hJ (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) (directCoarseSamples hJ s h m F (Z K) i) u -
        F u (directCoarseUpdate hJ s h z m F (Z K) u) =
      (lobattoInterpolate hJ (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ) (directCoarseSamples hJ s h m F (Z K) i) u -
        g (u : ℂ)) + (F u (Z K u) - F u (Z (K + 1) u)) := by
    rw [hgu]
    simp only [directCenteredField, hupd.symm]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ hnorm)
  rw [norm_sub_rev]
  exact hint

/-- The residual bound `(1 + 2N) · 2M/((ρ-1) ρ^N) + κ^{K+1} B₀` of the candidate after `K + 1`
updates: analytic interpolation error plus the contraction remainder. -/
def picardResidualBound (N : ℕ) (M ρ κ B₀ : ℝ) (K : ℕ) : ℝ :=
  (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) + κ ^ (K + 1) * B₀

/-- **Deterministic residual theorem for the coarse candidate** (`eq:integrated-picard-residual`
combined with contraction and the startup estimate). For the candidate `Z = Z^{[K+1]}` of
`directCoarsePicard` (`J = N + 1`; the source's final candidate is `K = N`):

* on every closed panel, every within-panel derivative `d` of `Z` satisfies
  `‖d - F_u(Z(u))‖ ≤ picardResidualBound`;
* on the startup interval, every derivative within it satisfies `‖d - F_u(Z(u))‖ ≤ δ₀`, the supplied
  startup residual bound;
* wherever `Z` has a genuine derivative `d` at `u ∈ [s, s+h]`, `‖d - F_u(Z(u))‖ ≤ max δ₀ R`.

Hypotheses: operator bound `hΛ`, Lipschitz bound `L` along consecutive iterates up to `K + 1`, the bound
`B₀` of the centered Euler data at the nodes, analytic extensions of the centered field of `Z^{[K]}` to
the ellipses `E_ρ(I_i)` bounded by `M` on their boundaries, and the startup residual `δ₀`. -/
theorem directCoarsePredictor_residual_le {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin (N + 1) → Fin (N + 1) → V) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
        Λ * B * (u - s))
    (z m : V) (F : ℝ → V → V) {L B₀ ρ M δ₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples (by omega : 2 ≤ N + 1) s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (K : ℕ)
    (hLip : ∀ j, j ≤ K → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u‖)
    (hρ : 1 < ρ)
    (hg : ∀ i : Fin (N + 1), ∃ g : ℂ → V,
      (∀ t ∈ directCoarsePanel (N + 1) s h i, g (t : ℂ) = directCenteredField F s m
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F K) t) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ) ρ M g)
    (hstart : ∀ u ∈ directCoarseStartupInterval (N + 1) s h,
      ‖Real.exp (u - s) • m - F u (directEulerCurve s z m u)‖ ≤ δ₀) :
    (∀ i : Fin (N + 1), ∀ u ∈ directCoarsePanel (N + 1) s h i, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
        (directCoarsePanel (N + 1) s h i) u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        picardResidualBound N M ρ (Λ * h * L) B₀ K) ∧
    (∀ u ∈ directCoarseStartupInterval (N + 1) s h, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
        (directCoarseStartupInterval (N + 1) s h) u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤ δ₀) ∧
    (∀ u ∈ Icc s (s + h), ∀ d : V,
      HasDerivAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        max δ₀ (picardResidualBound N M ρ (Λ * h * L) B₀ K)) := by
  have hJ : 2 ≤ N + 1 := by omega
  have hpanel : ∀ i : Fin (N + 1), ∀ u ∈ directCoarsePanel (N + 1) s h i, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d
        (directCoarsePanel (N + 1) s h i) u →
      ‖d - F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤
        picardResidualBound N M ρ (Λ * h * L) B₀ K := by
    intro i u hu d hd
    obtain ⟨d₀, hd₀, hb⟩ := directCoarsePicard_panel_residual_le hN s hh hΛ0 hΛ z m F hL hB₀0 hB₀ K
      hLip hρ hg i hu
    have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
    have := (uniqueDiffOn_Icc hab u hu).eq_deriv _ hd hd₀
    rw [this]; exact hb
  have hstartup : ∀ u ∈ directCoarseStartupInterval (N + 1) s h, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d
        (directCoarseStartupInterval (N + 1) s h) u →
      ‖d - F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤ δ₀ := by
    intro u hu d hd
    have hτ := directCoarseStartup_pos (N + 1) hh
    have hE : HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
        (Real.exp (u - s) • m) (directCoarseStartupInterval (N + 1) s h) u :=
      ((hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt).congr
        (fun x hx => directCoarsePicard_on_startup hJ s hh z m F (K + 1) hx)
        (directCoarsePicard_on_startup hJ s hh z m F (K + 1) hu)
    have hab : s < s + directCoarseStartup (N + 1) h := by linarith
    have := (uniqueDiffOn_Icc hab u hu).eq_deriv _ hd hE
    rw [this, directCoarsePicard_on_startup hJ s hh z m F (K + 1) hu]
    exact hstart u hu
  refine ⟨hpanel, hstartup, fun u hu d hd => ?_⟩
  have hcov := directCoarseStartupInterval_union_panels hJ s hh
  rw [← hcov] at hu
  rcases hu with hu | hu
  · exact (hstartup u hu d (hd.hasDerivWithinAt)).trans (le_max_left _ _)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact (hpanel i u hi d hd.hasDerivWithinAt).trans (le_max_right _ _)

/-- The residual bound at the `ρ_* = 1.04 = 26/25` ellipse: the interpolation term is
`50 (1 + 2N) M (25/26)^N`. -/
theorem picardResidualBound_rho_star (N : ℕ) (M κ B₀ : ℝ) (K : ℕ) :
    picardResidualBound N M (26 / 25) κ B₀ K =
      50 * (1 + 2 * N) * M * (25 / 26) ^ N + κ ^ (K + 1) * B₀ := by
  unfold picardResidualBound
  have h1 : ((26 / 25 : ℝ) - 1) = 1 / 25 := by norm_num
  have h2 : (26 / 25 : ℝ) ^ N = ((25 / 26 : ℝ) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
  have h3 : (25 / 26 : ℝ) ^ N ≠ 0 := by positivity
  rw [h1, h2]
  field_simp
  ring

/-- With `κ ≤ 1/4`, the contraction remainder is at most `4^{-(K+1)} B₀`. -/
theorem picardResidualBound_le_of_contraction (N : ℕ) (M ρ κ B₀ : ℝ) (K : ℕ) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 4) (hB₀ : 0 ≤ B₀) :
    picardResidualBound N M ρ κ B₀ K ≤
      (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) + (1 / 4) ^ (K + 1) * B₀ := by
  unfold picardResidualBound
  have : κ ^ (K + 1) ≤ (1 / 4) ^ (K + 1) := pow_le_pow_left₀ hκ0 hκ _
  nlinarith

/-- **Residual of the fine candidate** (single panel `[s, s+h]`): every derivative `d` of
`Z^{[K+1]}` of `directFinePicard` satisfies the same bound, given an analytic extension `g` of the
centered field of `Z^{[K]}` to `E_ρ([s, s+h])` bounded by `M`. -/
theorem directFinePredictor_residual_le {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin (N + 1) → V) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
        Λ * B * (u - s))
    (z m : V) (F : ℝ → V → V) {L B₀ ρ M : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ j, ‖directFineSamples (by omega : 2 ≤ N + 1) s h m F (directEulerCurve s z m) j‖ ≤ B₀)
    (K : ℕ)
    (hLip : ∀ j, j ≤ K → ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u) -
        F u (directFinePicard (by omega : 2 ≤ N + 1) s h z m F j u)‖ ≤
        L * ‖directFinePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u -
          directFinePicard (by omega : 2 ≤ N + 1) s h z m F j u‖)
    (hρ : 1 < ρ) (g : ℂ → V)
    (hg : ∀ t ∈ directFineInterval s h, g (t : ℂ) = directCenteredField F s m
        (directFinePicard (by omega : 2 ≤ N + 1) s h z m F K) t)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M g) :
    ∀ u ∈ Icc s (s + h), ∀ d : V,
      HasDerivAt (directFinePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d u →
      ‖d - F u (directFinePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        picardResidualBound N M ρ (Λ * h * L) B₀ K := by
  have hJ : 2 ≤ N + 1 := by omega
  intro u hu d hd
  have hupd : directFinePicard hJ s h z m F (K + 1) =
      directFineUpdate hJ s h z m F (directFinePicard hJ s h z m F K) := rfl
  have hres := norm_directFineUpdate_residual_le_of_analytic hN s hh (by simpa using hu) z m F
    (directFinePicard hJ s h z m F K) g hg hρ hf
  have hdiff := directFinePicard_diff_le hJ s hh hΛ0 hΛ z m F hL hB₀0 hB₀ K
    (fun j hj => hLip j hj.le) u hu
  have hLK := hLip K le_rfl u hu
  have hfield : ‖F u (directFinePicard hJ s h z m F K u) -
      F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤ (Λ * h * L) ^ (K + 1) * B₀ := by
    rw [norm_sub_rev, ← residual_field_term_eq]
    exact hLK.trans (mul_le_mul_of_nonneg_left hdiff hL)
  have hfield' : ‖F u (directFinePicard hJ s h z m F K u) -
      F u (directFineUpdate hJ s h z m F (directFinePicard hJ s h z m F K) u)‖ ≤
      (Λ * h * L) ^ (K + 1) * B₀ := hfield
  rw [hupd] at hd ⊢
  rw [hd.deriv] at hres
  refine hres.trans ?_
  unfold picardResidualBound
  linarith

section Joins

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Residual at a shared endpoint of two coarse panels**: both one-sided derivatives of
`Z^{[K+1]}` equal `F_t(Z^{[K]}(t))`, so both one-sided residuals equal the field difference, bounded by
`κ^{K+1} B₀` with no interpolation error (shared endpoints are nodes). -/
theorem directCoarsePicard_join_residual_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples hJ s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (K : ℕ)
    (hLip : ∀ j, j ≤ K → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m F (j + 1) u) - F u (directCoarsePicard hJ s h z m F j u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m F (j + 1) u - directCoarsePicard hJ s h z m F j u‖)
    (i j : Fin J) (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (F t (directCoarsePicard hJ s h z m F K t))
      (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (F t (directCoarsePicard hJ s h z m F K t))
      (Ici t) t ∧
    ‖F t (directCoarsePicard hJ s h z m F K t) - F t (directCoarsePicard hJ s h z m F (K + 1) t)‖ ≤
      (Λ * h * L) ^ (K + 1) * B₀ := by
  intro t
  obtain ⟨a1, a2⟩ := directCoarseUpdate_oneSided_join hJ s hh z m F (directCoarsePicard hJ s h z m F K)
    i j hij
  refine ⟨a1, a2, ?_⟩
  have ht : t ∈ Icc s (s + h) :=
    directCoarsePanel_subset_Icc hJ s hh i
      ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le, le_rfl⟩
  have hdiff := directCoarsePicard_diff_le hJ s hh hΛ0 hΛ z m F hL hB₀0 hB₀ K
    (fun j hj => hLip j hj.le) t ht
  rw [norm_sub_rev, ← residual_field_term_eq]
  exact (hLip K le_rfl t ht).trans (mul_le_mul_of_nonneg_left hdiff hL)

/-- **Residual at the startup join**: the right derivative is `F_t(Z^{[K]}(t))`, and `Z^{[K]}(t) =
Z^{[K+1]}(t)` there (both equal the Euler curve), so the right residual vanishes; the left derivative is
the Euler derivative `v_t m`. -/
theorem directCoarsePicard_startup_join_residual (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (K : ℕ) :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (Real.exp (t - s) • m) (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (F t (directCoarsePicard hJ s h z m F K t))
      (Ici t) t ∧
    F t (directCoarsePicard hJ s h z m F K t) - F t (directCoarsePicard hJ s h z m F (K + 1) t) = 0 ∧
    directCoarsePicard hJ s h z m F (K + 1) t = directEulerCurve s z m t := by
  intro t
  obtain ⟨a1, a2⟩ := directCoarseUpdate_oneSided_startup hJ s hh z m F (directCoarsePicard hJ s h z m F K)
  have ht : t ∈ directCoarseStartupInterval J s h := ⟨by
    have := directCoarseStartup_pos J hh; simp only [t]; linarith, le_rfl⟩
  refine ⟨a1, a2, ?_, directCoarsePicard_on_startup hJ s hh z m F (K + 1) ht⟩
  rw [directCoarsePicard_on_startup hJ s hh z m F K ht,
    directCoarsePicard_on_startup hJ s hh z m F (K + 1) ht, sub_self]

end Joins

end SqrtDiffusion.Predictor
