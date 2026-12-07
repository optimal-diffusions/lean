import SqrtDiffusion.Predictor.NovemberCausalRecurrence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Literal Gaussian-perturbed query coordinates and estimator, separate
from their distributional analysis. This module neither postulates nor
proves Gaussian law or learned-oracle accuracy. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

universe v
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nodeQueryScale (a : ℝ) : ℝ := Real.sqrt (1+a)

def nodeQueryTime (s t a : ℝ) : ℝ := s+t+Real.log (nodeQueryScale a)

def nodeQueryPoint (t a : ℝ) (x cache noise : E) : E :=
  (nodeQueryScale a)⁻¹ •
    (x + (a*Real.exp t) • cache + Real.sqrt a • noise)

/-- An actual nodal query draws its own noise, then makes exactly one call
at the manuscript's rescaled time/space point. Upstream `paidRun` ensures
nothing is sampled at index 0 or at the final knot. -/
def gaussianNodalOracle {M : Type → Type v} [Monad M]
    {r : ℕ} (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (draw : ℕ → M E) (query : ℝ → E → M E) (i : ℕ) (x : E) : M E := do
  let noise ← draw i
  let t := mesh.time i
  let value ← query (nodeQueryTime s t a) (nodeQueryPoint t a x cache noise)
  pure ((nodeQueryScale a)⁻¹ • value)

theorem nodeQueryScale_inv_le_one {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (nodeQueryScale a)⁻¹ ∧ (nodeQueryScale a)⁻¹ ≤ 1 := by
  have hb : 1 ≤ nodeQueryScale a := by
    unfold nodeQueryScale
    have h : Real.sqrt 1 ≤ Real.sqrt (1+a) := Real.sqrt_le_sqrt (by linarith)
    simpa using h
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hb), inv_le_one_of_one_le₀ hb⟩

/-- Eq. nodal-error-decomposition, including the exact scale of the learned
error. The score errors are not conditioned on success of the current draw. -/
theorem gaussian_query_error_decomposition
    (s t a : ℝ) (x cache noise : E)
    (learned exact : ℝ → E → E) :
    let u := nodeQueryTime s t a
    let y := nodeQueryPoint t a x cache noise
    let b := nodeQueryScale a
    b⁻¹ • learned u y - exact (s+t) x =
      (b⁻¹ • exact u y - exact (s+t) x) +
        b⁻¹ • (learned u y - exact u y) := by
  dsimp only
  rw [smul_sub]
  abel

theorem scaled_oracle_error_le {a : ℝ} (ha : 0 ≤ a) (error : E) :
    ‖(nodeQueryScale a)⁻¹ • error‖ ≤ ‖error‖ := by
  obtain ⟨h0,h1⟩ := nodeQueryScale_inv_le_one ha
  rw [norm_smul, Real.norm_of_nonneg h0]
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg error)

end SqrtDiffusion.Predictor.NovemberCausal
