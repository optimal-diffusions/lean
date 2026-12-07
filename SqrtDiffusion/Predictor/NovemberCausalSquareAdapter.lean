import SqrtDiffusion.Predictor.NovemberCausalMesh
import SqrtDiffusion.Predictor.NovemberCausalCells
import SqrtDiffusion.Predictor.NovemberCausalStability
import SqrtDiffusion.Predictor.SquareSpacedInterpolationFidelity
import SqrtDiffusion.Predictor.PanelIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Wire the manuscript's square-spaced interpolation into the verified
recurrence. The concrete weights and the certified causal mesh carry no
oracle calls; the only paid actions stay in `paidRun`.
-/

open scoped BigOperators
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

open SqrtDiffusion.Predictor

def squareBasis {r : ℕ} (j : Fin (r+1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ SquareSpaced.node j

def squarePrimitive {r : ℕ} (j : Fin (r+1)) (θ : ℝ) : ℝ :=
  (basedPolynomialPrimitive 0 (squareBasis j)).eval θ

/-- On a non-startup cell, return the proven earlier knot realizing its
square offset. Startup cells never consult their stencil. -/
def squareStencilIndex (m : ℕ) {r : ℕ} (i : ℕ) (j : Fin (r+1)) : ℕ :=
  if m ≤ i then backwardIndex m (i/m) (i%m) (j.val^2) else 0

theorem squareStencil_spec (H : ℝ) {m J r : ℕ} (hm : 0 < m)
    (hr : 2*r^2 ≤ m) {i : ℕ} (hi : m ≤ i) (j : Fin (r+1)) :
    squareStencilIndex m i j ≤ i ∧
      elapsedTime H m J (squareStencilIndex m i j) =
        elapsedTime H m J i -
          (elapsedTime H m J (i+1) - elapsedTime H m J i) * (j.val : ℝ)^2 := by
  simpa [squareStencilIndex, hi] using
    elapsed_square_stencil (H := H) J hm hi hr (Nat.le_of_lt_succ j.isLt)

def squareMesh (H : ℝ) (m J r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m) : NodalMesh r where
  time := elapsedTime H m J
  startup := m
  stencil := squareStencilIndex m
  prior := by
    intro i j
    by_cases hi : m ≤ i
    · exact (squareStencil_spec H (J := J) hm hr hi j).1
    · simp [squareStencilIndex, hi]
  primitive j := squarePrimitive j 1

def squareWeights (H : ℝ) (m J r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m) :
    CellWeights (squareMesh H m J r hm hr) where
  weight j := lagrangeWeight SquareSpaced.node j
  antiderivative := squarePrimitive
  zero_eq j := basedPolynomialPrimitive_eval_self 0 (squareBasis j)
  one_eq _ := rfl
  deriv j θ := hasDerivAt_basedPolynomialPrimitive 0 θ (squareBasis j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact sum-of-weights bound on the next real cell, combined with the
normalized Taylor fit and a uniform bound on the stored residual errors.
This is the deterministic component that will consume the source's analytic
Taylor and learned-query estimates. -/
theorem square_cell_velocity_error
    (H : ℝ) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : E) (estimate : ℕ → E → E) (centeredExact : ℝ → E)
    {i : ℕ} (hi : m ≤ i) {t ε D : ℝ}
    (hD : 0 ≤ D)
    (hh : elapsedTime H m J (i+1) ≠ elapsedTime H m J i)
    (hθ0 : 0 ≤ (t - elapsedTime H m J i) /
      (elapsedTime H m J (i+1) - elapsedTime H m J i))
    (hθ1 : (t - elapsedTime H m J i) /
      (elapsedTime H m J (i+1) - elapsedTime H m J i) ≤ 1)
    (c : Fin (r+1) → E)
    (hpoly : ∀ x ∈ Set.Icc (-((r : ℝ)^2)) 1,
       ‖centeredExact (elapsedTime H m J i +
          (elapsedTime H m J (i+1) - elapsedTime H m J i)*x)
        - vectorPolynomialEval c x‖ ≤ ε)
    (hdata : let mesh := squareMesh H m J r hm hr
      ∀ j, ‖datum mesh cache estimate (history mesh z cache estimate i) (mesh.stencil i j) -
        centeredExact (mesh.time (mesh.stencil i j))‖ ≤ D) :
    let mesh := squareMesh H m J r hm hr
    ‖cellVelocity mesh (squareWeights H m J r hm hr) cache estimate z i t -
      (Real.exp t • cache + centeredExact t)‖ ≤ 20*D + 21*ε := by
  let mesh := squareMesh H m J r hm hr
  let s := elapsedTime H m J i
  let h := elapsedTime H m J (i+1) - elapsedTime H m J i
  let θ := (t-s)/h
  let g := fun x => centeredExact (s+h*x)
  let b := fun j : Fin (r+1) => lagrangeWeight SquareSpaced.node j θ
  let data := fun j => datum mesh cache estimate (history mesh z cache estimate i) (mesh.stencil i j)
  let exactData := fun j : Fin (r+1) => g (SquareSpaced.node j)
  have hreal : s+h*θ = t := by
    dsimp [θ]
    have hne : h ≠ 0 := sub_ne_zero.mpr hh
    field_simp; ring
  have hd : ∀ j, ‖data j - exactData j‖ ≤ D := by
    intro j
    have hnode : mesh.time (mesh.stencil i j) = s+h*SquareSpaced.node j := by
      change elapsedTime H m J (squareStencilIndex m i j) =
        s+h*SquareSpaced.node j
      rw [(squareStencil_spec H hm hr hi j).2]
      unfold SquareSpaced.node
      dsimp [s, h]
      ring
    simpa only [data, exactData, g, ← hnode] using hdata j
  have hfit : ‖(∑ j, b j • exactData j) - centeredExact t‖ ≤ 21*ε := by
    have hg : g θ = centeredExact t := by rw [show g θ = centeredExact (s+h*θ) from rfl, hreal]
    have hl := SquareSpaced.norm_interpolate_error_le_of_polynomial g c hθ0 hθ1 hpoly
    rw [hg] at hl
    exact hl
  have hbound : (∑ j, |b j|) ≤ 20 :=
    SquareSpaced.factor_le_twenty r θ hθ0 hθ1
  have hharm := cell_velocity_error b data exactData (centeredExact t) hD hbound hd hfit
  change ‖(Real.exp t • cache + ∑ j, b j • data j) -
    (Real.exp t • cache + centeredExact t)‖ ≤ _
  have hcancel : (Real.exp t • cache + ∑ j, b j • data j) -
      (Real.exp t • cache + centeredExact t) = (∑ j, b j • data j) - centeredExact t := by
    abel
  rw [hcancel]
  exact hharm

end SqrtDiffusion.Predictor.NovemberCausal
