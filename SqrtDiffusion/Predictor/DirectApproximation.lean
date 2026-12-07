import SqrtDiffusion.Predictor.InterpolationError
import SqrtDiffusion.Predictor.DirectUpdate

/-!
# Polynomial-approximation bounds for the actual direct predictor

These consumers apply the explicit-polynomial transfer to the exact direct
Lobatto construction. The coarse closed-panel statement uses the within-panel
derivative, preserving endpoint direction. No estimate is made on the startup
interval. In the update residual, the previous-versus-new field difference is
retained explicitly; no Picard contraction is assumed or proved here.

The Bernstein-ellipse analytic approximation and the posterior/Picard bounds
needed for the manuscript's final small residual remain separate obligations.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the actual integrated interpolant has the transferred
error throughout its real panel, including both endpoints. -/
theorem norm_integratedLobatto_deriv_sub_le_of_polynomial (hN : 0 < N)
    {a b u : ℝ} (hab : a < b) (hu : u ∈ Icc a b)
    (f : ℝ → E) (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ Icc a b, ‖f t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (integratedLobatto (by omega : 2 ≤ N + 1) a b
      (fun j => f (lobattoNode (N + 1) (by omega) a b j))) u - f u‖ ≤
        (1 + 2 * N) * ε := by
  rw [(hasDerivAt_integratedLobatto _ _ _ _ _).deriv, norm_sub_rev]
  exact norm_lobattoInterpolate_error_le_of_polynomial hN hab hu f c hε happrox

/-- Fine integration uses the actual one-panel samples and has no startup term. -/
theorem norm_directFineNodalIntegral_deriv_sub_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (f : ℝ → E) (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directFineInterval s h, ‖f t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directFineNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun j => f (lobattoNode (N + 1) (by omega) s (s + h) j))) u - f u‖ ≤
        (1 + 2 * N) * ε :=
  norm_integratedLobatto_deriv_sub_le_of_polynomial hN (by linarith) hu f c hε happrox

/-- Coarse integration is bounded on the interior of its actual dyadic panel.
There is no contribution from already completed panels to this derivative. -/
theorem norm_directCoarseNodalIntegral_deriv_sub_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i)
    (f : ℝ → E) (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      ‖f t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun k j => f (lobattoNode (N + 1) (by omega)
        (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) j))) u - f u‖ ≤
        (1 + 2 * N) * ε := by
  rw [(hasDerivAt_directCoarseNodalIntegral _ s hh _ i hu).deriv, norm_sub_rev]
  exact norm_lobattoInterpolate_error_le_of_polynomial hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i))
    ⟨hu.1.le, hu.2.le⟩ f c hε happrox

/-- At a closed coarse panel's endpoints this is its one-sided, within-panel
error. It does not identify the two adjacent one-sided derivatives. -/
theorem norm_directCoarseNodalIntegral_derivWithin_sub_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanel (N + 1) s h i)
    (f : ℝ → E) (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      ‖f t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖derivWithin (directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h
      (fun k j => f (lobattoNode (N + 1) (by omega)
        (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) j)))
      (directCoarsePanel (N + 1) s h i) u - f u‖ ≤ (1 + 2 * N) * ε := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  rw [(hasDerivWithinAt_directCoarseNodalIntegral _ s hh _ i hu).derivWithin
    (uniqueDiffOn_Icc hab u hu), norm_sub_rev]
  exact norm_lobattoInterpolate_error_le_of_polynomial hN hab hu f c hε happrox

/-- Interpolation error for a fine update, evaluated against the previous curve's
field. This isolates the interpolation part of the Picard residual. -/
theorem norm_directFineUpdate_defect_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directFineInterval s h,
      ‖directCenteredField F s m previous t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (previous u)‖ ≤ (1 + 2 * N) * ε := by
  rw [(hasDerivAt_directFineUpdate _ _ _ _ _ _ _ _).deriv]
  have heq : Real.exp (u - s) • m + lobattoInterpolate (by omega : 2 ≤ N + 1)
      s (s + h) (directFineSamples (by omega) s h m F previous) u - F u (previous u) =
      lobattoInterpolate (by omega : 2 ≤ N + 1) s (s + h)
        (directFineSamples (by omega) s h m F previous) u -
        directCenteredField F s m previous u := by unfold directCenteredField; abel
  rw [heq, norm_sub_rev]
  exact norm_lobattoInterpolate_error_le_of_polynomial hN (by linarith) hu
    (directCenteredField F s m previous) c hε happrox

/-- The corresponding defect on an actual non-startup coarse panel. -/
theorem norm_directCoarseUpdate_defect_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i)
    (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      ‖directCenteredField F s m previous t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (previous u)‖ ≤ (1 + 2 * N) * ε := by
  rw [(hasDerivAt_directCoarseUpdate _ s hh _ _ _ _ i hu).deriv]
  have heq : Real.exp (u - s) • m + lobattoInterpolate (by omega : 2 ≤ N + 1)
      (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ)
      (directCoarseSamples (by omega) s h m F previous i) u - F u (previous u) =
      lobattoInterpolate (by omega : 2 ≤ N + 1)
        (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ)
        (directCoarseSamples (by omega) s h m F previous i) u -
        directCenteredField F s m previous u := by unfold directCenteredField; abel
  rw [heq, norm_sub_rev]
  exact norm_lobattoInterpolate_error_le_of_polynomial hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)) ⟨hu.1.le, hu.2.le⟩
    (directCenteredField F s m previous) c hε happrox

/-- The true fine-update residual keeps the consecutive-iterate field difference.
A bound on that second term requires a separate Picard argument. -/
theorem norm_directFineUpdate_residual_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (hu : u ∈ directFineInterval s h)
    (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directFineInterval s h,
      ‖directCenteredField F s m previous t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ ≤
        (1 + 2 * N) * ε + ‖F u (previous u) -
          F u (directFineUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (F u (previous u)) _).trans
    (add_le_add (norm_directFineUpdate_defect_le_of_polynomial
      hN s hh hu z m F previous c hε happrox) le_rfl)

/-- The true coarse-update residual has the same two distinct contributions.
This is not a complete small-residual certificate. -/
theorem norm_directCoarseUpdate_residual_le_of_polynomial (hN : 0 < N)
    (s : ℝ) {h u : ℝ} (hh : 0 < h) (i : Fin (N + 1))
    (hu : u ∈ directCoarsePanelInterior (N + 1) s h i)
    (z m : E) (F : ℝ → E → E) (previous : ℝ → E)
    (c : Fin (N + 1) → E) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ directCoarsePanel (N + 1) s h i,
      ‖directCenteredField F s m previous t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖deriv (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous) u -
      F u (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ ≤
        (1 + 2 * N) * ε + ‖F u (previous u) -
          F u (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous u)‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (F u (previous u)) _).trans
    (add_le_add (norm_directCoarseUpdate_defect_le_of_polynomial
      hN s hh i hu z m F previous c hε happrox) le_rfl)

end SqrtDiffusion.Predictor
