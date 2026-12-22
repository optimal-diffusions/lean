import SqrtDiffusion.CurrentUpper.PredictorNodalFidelity
import SqrtDiffusion.CurrentUpper.Predictor

/-! Sharp cell comparison uses consistency of the actual exact-data
interpolant, so the Taylor error is not multiplied by a second Lebesgue bound. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal Set
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact split into perturbed nodal data, exact-data consistency and the
cached Euler term. This bound applies at both endpoints of the cell. -/
theorem source_cell_error_from_datums {H : ℝ} {m J r : ℕ} (hm : 0<m) (hr : 2*r^2 ≤ m)
    (z cache : E) (oracle : ℕ → E → E) (exactVelocity centered : ℝ → E)
    {i : ℕ} (hi : m ≤ i) {t θ nodalError consistencyError cacheError : ℝ}
    (hθ : θ=(t-elapsedTime H m J i)/(elapsedTime H m J (i+1)-elapsedTime H m J i))
    (hθ0 : 0≤θ) (hθ1 : θ≤1) (hnode0 : 0≤nodalError)
    (hcache : ‖Real.exp t • cache+centered t-exactVelocity t‖≤cacheError)
    (hdata : let mesh := squareMesh H m J r hm hr
      ∀ j,‖datum mesh cache oracle (history mesh z cache oracle i) (mesh.stencil i j)-
        centered (mesh.time (mesh.stencil i j))‖≤nodalError)
    (hconsist : let mesh := squareMesh H m J r hm hr
      ‖vectorInterpolate SquareSpaced.node (fun j => centered (mesh.time (mesh.stencil i j))) θ-
        centered t‖≤consistencyError) :
    let mesh := squareMesh H m J r hm hr
    ‖causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle i t-exactVelocity t‖≤
      23*nodalError+consistencyError+cacheError := by
  intro mesh
  let data := fun j => datum mesh cache oracle (history mesh z cache oracle i) (mesh.stencil i j)
  let trueData := fun j => centered (mesh.time (mesh.stencil i j))
  have hb : ‖vectorInterpolate SquareSpaced.node (data-trueData) θ‖≤23*nodalError := by
    exact (norm_vectorInterpolate_le_of_le SquareSpaced.node (data-trueData) θ nodalError hdata).trans
      (mul_le_mul_of_nonneg_right (quadratic_lagrange_sum_le_23 r hθ0 hθ1) hnode0)
  have hsub : vectorInterpolate SquareSpaced.node (data-trueData) θ=
      vectorInterpolate SquareSpaced.node data θ-vectorInterpolate SquareSpaced.node trueData θ := by
    simp only [vectorInterpolate,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  rw [hsub] at hb
  have hd := (norm_add_le _ _).trans (add_le_add hb hconsist)
  have hc := (norm_add_le _ _).trans (add_le_add hd hcache)
  have he : causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle i t-exactVelocity t=
      ((vectorInterpolate SquareSpaced.node data θ-vectorInterpolate SquareSpaced.node trueData θ)+
        (vectorInterpolate SquareSpaced.node trueData θ-centered t))+
        (Real.exp t • cache+centered t-exactVelocity t) := by
    simp only [causalVelocity,show ¬i<mesh.startup from not_lt.mpr hi,ite_false,cellVelocity]
    have hθ' : (t-mesh.time i)/(mesh.time (i+1)-mesh.time i)=θ := hθ.symm
    rw [hθ']
    change (Real.exp t • cache+vectorInterpolate SquareSpaced.node data θ)-exactVelocity t=_
    abel
  rw [he]
  exact hc

/-- Literal source numerical sum, retaining room below epsilon/2. -/
theorem source_cell_error_margin {ε c L radius : ℝ} (hε : 0≤ε) (hc : 94*c≤1/32)
    (hshort : 23*L*radius≤ε/4) :
    23*(L*radius+(4*c+1/800)*ε)+ε/16+2*c*ε≤ε/2 := by
  nlinarith only [hshort,mul_le_mul_of_nonneg_right hc hε,hε]

end SqrtDiffusion.CurrentUpper
