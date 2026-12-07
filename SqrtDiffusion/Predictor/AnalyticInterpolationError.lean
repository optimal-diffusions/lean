import SqrtDiffusion.Predictor.AnalyticApproximation
import SqrtDiffusion.Predictor.DirectApproximation

/-!
# Geometric interpolation and derivative error from analyticity on a Bernstein ellipse

Composition of the analytic Chebyshev approximation theorem
`exists_vectorPolynomial_approximation` with the dimension-free transfer theorem
`norm_lobattoInterpolate_error_le_of_polynomial` and its direct-integral consumers.
For `f : ℂ → V` complex differentiable on an open neighbourhood of the closed filled Bernstein
ellipse `E_ρ([a, b])` and bounded by `M` on its boundary curve, the actual `N + 1`-node Lobatto
interpolant of `t ↦ f t` has error at most `(1 + 2 N) · 2 M / ((ρ - 1) ρ^N)` on the real panel
(source node count `J = N + 1`, exponent `ρ^{1-J} = ρ^{-N}`), and so does the derivative error of the
actual integrated interpolants and the interpolation defect of the direct updates.

`V` is a complex Banach space; the real structure is `NormedSpace.complexToReal`.
The real function is `t ↦ f (t : ℂ)`.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `f` is complex differentiable on an open neighbourhood of the closed filled Bernstein ellipse
`E_ρ([a, b])` and bounded by `M` on its boundary curve. -/
def AnalyticOnBernsteinEllipse (a b ρ M : ℝ) (f : ℂ → V) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ f U ∧ joukowskiFilledEllipse a b ρ ⊆ U ∧
    ∀ z ∈ joukowskiEllipse a b ρ, ‖f z‖ ≤ M

/-- A bound on the whole closed filled ellipse (as in the manuscript's `sup_{E_ρ(I)}|f|`)
implies the bound on its boundary curve required above. -/
theorem AnalyticOnBernsteinEllipse.of_filled_bound {a b ρ M : ℝ} {f : ℂ → V} (hρ : 1 ≤ ρ)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hsub : joukowskiFilledEllipse a b ρ ⊆ U)
    (hM : ∀ z ∈ joukowskiFilledEllipse a b ρ, ‖f z‖ ≤ M) :
    AnalyticOnBernsteinEllipse a b ρ M f :=
  ⟨U, hU, hf, hsub, fun z hz => hM z (joukowskiEllipse_subset_filled hρ hz)⟩

/-- The common polynomial hypothesis of the T4 transfer theorem, discharged from analyticity. -/
theorem exists_polynomial_approx_of_analytic [CompleteSpace V] {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b)
    (hρ : 1 < ρ) (hf : AnalyticOnBernsteinEllipse a b ρ M f) (N : ℕ) :
    ∃ c : Fin (N + 1) → V, 0 ≤ 2 * M / ((ρ - 1) * ρ ^ N) ∧
      ∀ t ∈ Icc a b, ‖f (t : ℂ) - vectorPolynomialEval c t‖ ≤ 2 * M / ((ρ - 1) * ρ ^ N) := by
  obtain ⟨U, hU, hfU, hsub, hM⟩ := hf
  obtain ⟨c, hc⟩ := exists_vectorPolynomial_approximation hab hρ hU hfU hsub hM N
  exact ⟨c, (norm_nonneg _).trans (hc a ⟨le_rfl, hab.le⟩), hc⟩

/-- **Geometric Lobatto interpolation error** from analyticity on the Bernstein ellipse. -/
theorem norm_lobattoInterpolate_error_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N) {a b u ρ M : ℝ}
    {f : ℂ → V} (hab : a < b) (hu : u ∈ Icc a b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) :
    ‖f (u : ℂ) - lobattoInterpolate (by omega : 2 ≤ N + 1) a b
      (fun j => f ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ)) u‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf N
  exact norm_lobattoInterpolate_error_le_of_polynomial hN hab hu (fun t : ℝ => f (t : ℂ)) c hε hc

/-- **Derivative error of the actual integrated Lobatto interpolant**, on the whole real panel
including both endpoints. -/
theorem norm_integratedLobatto_deriv_sub_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N) {a b u ρ M : ℝ}
    {f : ℂ → V} (hab : a < b) (hu : u ∈ Icc a b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) :
    ‖deriv (integratedLobatto (by omega : 2 ≤ N + 1) a b
      (fun j => f ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ))) u - f (u : ℂ)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf N
  exact norm_integratedLobatto_deriv_sub_le_of_polynomial hN hab hu (fun t : ℝ => f (t : ℂ)) c hε hc

/-- **Single-panel fine form**: the derivative of the actual fine nodal integral on
`[s, s + h]`. The ellipse is `E_ρ([s, s + h])`. -/
theorem norm_directFineNodalIntegral_deriv_sub_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} {f : ℂ → V} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (hρ : 1 < ρ) (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) :
    ‖deriv (directFineNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun j => f ((lobattoNode (N + 1) (by omega) s (s + h) j : ℝ) : ℂ))) u - f (u : ℂ)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic (by linarith : s < s + h) hρ hf N
  exact norm_directFineNodalIntegral_deriv_sub_le_of_polynomial hN s hh hu
    (fun t : ℝ => f (t : ℂ)) c hε hc

/-- Coarse panel `i`, interior points: ellipse `E_ρ` of that dyadic panel. -/
theorem norm_directCoarseNodalIntegral_deriv_sub_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} {f : ℂ → V} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) ρ M f) :
    ‖deriv (directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun k j => f ((lobattoNode (N + 1) (by omega)
        (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) j : ℝ) : ℂ))) u - f (u : ℂ)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf N
  exact norm_directCoarseNodalIntegral_deriv_sub_le_of_polynomial hN s hh i hu
    (fun t : ℝ => f (t : ℂ)) c hε hc

/-- Coarse panel `i`, closed panel with the one-sided (within-panel) derivative. -/
theorem norm_directCoarseNodalIntegral_derivWithin_sub_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} {f : ℂ → V} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanel (N + 1) s h i) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) ρ M f) :
    ‖derivWithin (directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun k j => f ((lobattoNode (N + 1) (by omega)
        (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) j : ℝ) : ℂ)))
      (directCoarsePanel (N + 1) s h i) u - f (u : ℂ)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf N
  exact norm_directCoarseNodalIntegral_derivWithin_sub_le_of_polynomial hN s hh i hu
    (fun t : ℝ => f (t : ℂ)) c hε hc

/-- Interpolation defect of the fine update when the centered field of the previous curve
(restricted to `[s, s + h]`) has an analytic extension `g` to the Bernstein ellipse. -/
theorem norm_directFineUpdate_defect_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (z m : V) (F : ℝ → V → V) (previous : ℝ → V) (g : ℂ → V)
    (hg : ∀ t ∈ directFineInterval s h, g (t : ℂ) = directCenteredField F s m previous t)
    (hρ : 1 < ρ) (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M g) :
    ‖deriv (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (previous u)‖ ≤ (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic (by linarith : s < s + h) hρ hf N
  refine norm_directFineUpdate_defect_le_of_polynomial hN s hh hu z m F previous c hε ?_
  intro t ht
  rw [← hg t ht]
  exact hc t ht

/-- True residual of the fine update: the analytic interpolation term plus the retained
difference of the consecutive-iterate fields. -/
theorem norm_directFineUpdate_residual_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (z m : V) (F : ℝ → V → V) (previous : ℝ → V) (g : ℂ → V)
    (hg : ∀ t ∈ directFineInterval s h, g (t : ℂ) = directCenteredField F s m previous t)
    (hρ : 1 < ρ) (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M g) :
    ‖deriv (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) + ‖F u (previous u) -
          F u (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (F u (previous u)) _).trans
    (add_le_add (norm_directFineUpdate_defect_le_of_analytic hN s hh hu z m F previous g hg hρ hf)
      le_rfl)

/-- Interpolation defect of the coarse update on the interior of panel `i`. -/
theorem norm_directCoarseUpdate_defect_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i)
    (z m : V) (F : ℝ → V → V) (previous : ℝ → V) (g : ℂ → V)
    (hg : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      g (t : ℂ) = directCenteredField F s m previous t)
    (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) ρ M g) :
    ‖deriv (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (previous u)‖ ≤ (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  obtain ⟨c, hε, hc⟩ := exists_polynomial_approx_of_analytic hab hρ hf N
  refine norm_directCoarseUpdate_defect_le_of_polynomial hN s hh i hu z m F previous c hε ?_
  intro t ht
  rw [← hg t ht]
  exact hc t ht

/-- True residual of the coarse update on the interior of panel `i`. -/
theorem norm_directCoarseUpdate_residual_le_of_analytic [CompleteSpace V] {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h u ρ M : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i)
    (z m : V) (F : ℝ → V → V) (previous : ℝ → V) (g : ℂ → V)
    (hg : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      g (t : ℂ) = directCenteredField F s m previous t)
    (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) ρ M g) :
    ‖deriv (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ ≤
        (1 + 2 * N) * (2 * M / ((ρ - 1) * ρ ^ N)) + ‖F u (previous u) -
          F u (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (F u (previous u)) _).trans
    (add_le_add (norm_directCoarseUpdate_defect_le_of_analytic hN s hh i hu z m F previous g hg
      hρ hf) le_rfl)

end SqrtDiffusion.Predictor
