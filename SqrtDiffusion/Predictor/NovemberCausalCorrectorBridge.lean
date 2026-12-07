import SqrtDiffusion.Predictor.NovemberCausalCells
import SqrtDiffusion.Corrector.RemainingDriftAlgebra
import Mathlib.Tactic.Module

/-!
Deterministic bridge from the physical causal predictor to the lagged guide's
remaining drift. The Gaussian conditional tilt identity and moment/score
estimates remain external hypotheses, not new axioms.
-/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

open SqrtDiffusion.Corrector.RemainingDrift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def causalPoint {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (t : ℝ) : E :=
  if i < m.startup then euler z cache t else cellPosition m w z cache oracle i t

def causalVelocity {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (t : ℝ) : E :=
  if i < m.startup then Real.exp t • cache else cellVelocity m w cache oracle z i t

theorem hasDerivAt_causalPoint {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (t : ℝ)
    (hh : m.time (i+1) ≠ m.time i) :
    HasDerivAt (causalPoint m w z cache oracle i)
      (causalVelocity m w z cache oracle i t) t := by
  by_cases hi : i < m.startup
  · have he : causalPoint m w z cache oracle i = euler z cache := by
      funext t
      simp [causalPoint, hi]
    simp only [he, causalVelocity, hi, ite_true]
    exact hasDerivAt_euler z cache t
  · have he : causalPoint m w z cache oracle i = cellPosition m w z cache oracle i := by
      funext t
      simp [causalPoint, hi]
    simp only [he, causalVelocity, hi, ite_false]
    exact hasDerivAt_cellPosition m w z cache oracle i t hh

/-- Exact deterministic bound at the guide's lagged causal position. The
hypothesis `hmean` is the Gaussian posterior representation at the observation,
and the terms on the right are the tilt, centered mean, and predictor defect. -/
theorem causal_remaining_drift {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E)
    (posterior : ℝ → E → E) (i : ℕ)
    {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1/2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1)
    (mean tilt : E)
    (hmean : let t := lag η τ
      let x := causalPoint m w z cache oracle i t
      mean = representedMean η τ cache (posterior t x - Real.exp t • cache) tilt) :
    let t := lag η τ
    let x := causalPoint m w z cache oracle i t
    let v := causalVelocity m w z cache oracle i t
    ‖(1+η) • mean - forcing η τ cache (v - Real.exp t • cache)‖ ≤
      ((3/2) * Real.exp (1/2)) * ‖tilt‖ +
      (4 * Real.exp (1/2) * η) * ‖posterior t x - Real.exp t • cache‖ +
      ‖posterior t x - v‖ := by
  dsimp only at hmean ⊢
  let t := lag η τ
  let x := causalPoint m w z cache oracle i t
  let v := causalVelocity m w z cache oracle i t
  have hv : v - Real.exp t • cache =
      (posterior t x - Real.exp t • cache) - (posterior t x-v) := by
    abel
  exact norm_residual_le hη0 hη hτ0 hτ cache
    (v - Real.exp t • cache) mean (posterior t x - Real.exp t • cache)
    tilt (posterior t x-v) hmean hv

end SqrtDiffusion.Predictor.NovemberCausal
