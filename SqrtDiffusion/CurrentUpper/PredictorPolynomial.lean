import SqrtDiffusion.CurrentUpper.PredictorNodalFidelity

/-! Degree and uniqueness for the literal square-stencil velocity on each
non-startup cell. The Euler term is removed before asserting polynomiality. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monomial coefficients of the vector Lagrange interpolant. -/
def squareVectorCoefficients {r : ℕ} (data : Fin (r+1) → E) (k : Fin (r+1)) : E :=
  ∑ j : Fin (r+1),(squareBasis j).coeff k • data j

/-- The actual finite-sum interpolant is a vector polynomial of degree at
most r, with one common coefficient array for all linear coordinates. -/
theorem squareVectorCoefficients_eval {r : ℕ} (data : Fin (r+1) → E) (θ : ℝ) :
    vectorPolynomialEval (squareVectorCoefficients data) θ =
      vectorInterpolate SquareSpaced.node data θ := by
  unfold vectorPolynomialEval squareVectorCoefficients vectorInterpolate
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  congr 1
  have hd : (squareBasis (r:=r) j).natDegree < r+1 := by
    rw [squareBasis,Lagrange.natDegree_basis (SquareSpaced.node_injective r).injOn (Finset.mem_univ j)]
    simp
  have he := Polynomial.eval_eq_sum_range' hd θ
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [lagrangeWeight,squareBasis,mul_comm] using he.symm

/-- A degree-at-most-r vector polynomial is uniquely determined by these
r+1 distinct square-stencil values. This holds on the entire real line. -/
theorem squareVectorPolynomial_unique {r : ℕ} (data : Fin (r+1) → E)
    (c : Fin (r+1) → E)
    (hc : ∀ j,vectorPolynomialEval c (SquareSpaced.node j)=data j) (θ : ℝ) :
    vectorPolynomialEval c θ=vectorInterpolate SquareSpaced.node data θ := by
  rw [← vectorInterpolate_vectorPolynomialEval SquareSpaced.node (SquareSpaced.node_injective r) c θ]
  congr 1
  funext j
  exact hc j

/-- On a non-startup cell, the exact constructed velocity minus its Euler
term is the unique degree-at-most-r polynomial through the recorded stencil. -/
theorem source_cell_polynomial {H : ℝ} (hH : 0<H) {m J r : ℕ} (hm : 0<m) (hr : 2*r^2 ≤ m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (hi : m ≤ i) :
    let mesh := squareMesh H m J r hm hr
    let raw := sourceOracle mesh cache oracle
    let data := fun j : Fin (r+1) => datum mesh cache raw (history mesh z cache raw i) (mesh.stencil i j)
    let velocity := fun θ : ℝ => causalVelocity mesh (squareWeights H m J r hm hr) z cache raw i
      (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)-
      Real.exp (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ) • cache
    (∃ c : Fin (r+1) → E,∀ θ,velocity θ=vectorPolynomialEval c θ) ∧
    (∀ j,velocity (SquareSpaced.node j)=data j) ∧
    (∀ c : Fin (r+1) → E,(∀ j,vectorPolynomialEval c (SquareSpaced.node j)=data j) →
      ∀ θ,vectorPolynomialEval c θ=velocity θ) := by
  intro mesh raw data velocity
  have hstep : mesh.time (i+1)-mesh.time i≠0 := by
    exact sub_ne_zero.mpr (ne_of_gt (elapsedTime_lt_succ hH hm J i))
  have hv (θ : ℝ) : velocity θ=vectorInterpolate SquareSpaced.node data θ := by
    dsimp only [velocity,causalVelocity]
    simp only [show ¬i<mesh.startup from not_lt.mpr hi,ite_false]
    dsimp only [cellVelocity,squareWeights]
    have ht : (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ-mesh.time i)/
        (mesh.time (i+1)-mesh.time i)=θ := by field_simp; ring
    rw [ht,add_sub_cancel_left]
    rfl
  refine ⟨⟨squareVectorCoefficients data,fun θ => (hv θ).trans (squareVectorCoefficients_eval data θ).symm⟩,?_,?_⟩
  · intro j
    rw [hv]
    exact vectorInterpolate_at_node SquareSpaced.node (SquareSpaced.node_injective r) data j
  · intro c hc θ
    exact (squareVectorPolynomial_unique data c hc θ).trans (hv θ).symm

end SqrtDiffusion.CurrentUpper
