import SqrtDiffusion.Posterior.GaussianHypercontractivity

/-! # Gaussian reflection on a pair of independent standard Gaussians

The orthogonal reflection `(g,g') ↦ (a g + b g', b g - a g')` with `a² + b² = 1`
preserves `γ ⊗ γ` on `EuclideanSpace ℝ ι`. It is the coordinate change between the
two decompositions of the Gaussian noise in the proof of `lem:mmse-increment`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem measurePreserving_gaussianReflection (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : E × E => (a • p.1 + b • p.2, b • p.1 - a • p.2))
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let T := Posterior.gaussianCoordinateEquiv e
  have hi := Posterior.measurePreserving_gaussianCoordinateEquiv_symm e
  have he := Posterior.measurePreserving_gaussianCoordinateEquiv e
  have hr : MeasurePreserving (GaussianFin.rotCLM (n := Module.finrank ℝ E) a b)
      ((GaussianFin.γFin (Module.finrank ℝ E)).prod (GaussianFin.γFin (Module.finrank ℝ E)))
      ((GaussianFin.γFin (Module.finrank ℝ E)).prod (GaussianFin.γFin (Module.finrank ℝ E))) :=
    ⟨by fun_prop, GaussianFin.rotCLM_map_coeff a b hab⟩
  have hc := (he.prod he).comp (hr.comp (hi.prod hi))
  convert hc using 1
  funext p
  change (a • p.1 + b • p.2, b • p.1 - a • p.2) =
    (T (a • T.symm p.1 + b • T.symm p.2), T (b • T.symm p.1 + (-a) • T.symm p.2))
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, neg_smul, map_neg, sub_eq_add_neg]

end SqrtDiffusion.Complexity.V3Mmse
