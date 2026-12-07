import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordPoint
import SqrtDiffusion.Posterior.ChannelSpatialDifferentiation
import Mathlib.Analysis.Complex.RealDeriv

/-! # Literal affine parameter paths, with a separate startup path -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : Bool → EuclideanSpace ℝ ι)

theorem coarseTwoStartChordParameter_affine (n : ℕ) (q : Fin J) (lam t : ℝ) (u : ℂ) :
    coarseTwoStartChordParameter prior hJ s h x n q t u =
      spatialAffineParameter (coarseTwoStartChordParameter prior hJ s h x n q lam u)
        (coarsePicardComplexPoint prior hJ s h (x true) n q u-
          coarsePicardComplexPoint prior hJ s h (x false) n q u) ((t-lam:ℝ):ℂ) := by
  apply Prod.ext
  · rfl
  · simp only [coarseTwoStartChordParameter,coarseTwoStartChordPoint,spatialAffineParameter,
      Complex.ofReal_sub]
    module

theorem coarseTwoStartStartupParameter_affine (lam t : ℝ) :
    channelComplexRealParameter 0 (t • (x true-x false)) =
      spatialAffineParameter (channelComplexRealParameter 0 (lam • (x true-x false)))
        (realEuclideanComplexification (x true-x false)) ((t-lam:ℝ):ℂ) := by
  apply Prod.ext
  · rfl
  · simp only [channelComplexRealParameter,spatialAffineParameter,map_smul,
      Complex.ofReal_sub]
    module

end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Posterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- Restriction and translation of an actually established complex derivative. -/
theorem hasDerivAt_complex_local_real_path {f : ℂ → E} {v : E}
    (hd : HasDerivAt f v 0) (lam : ℝ) :
    HasDerivAt (fun t : ℝ => f ((t-lam:ℝ):ℂ)) v lam := by
  have ht : HasDerivAt (fun t : ℝ => ((t-lam:ℝ):ℂ)) (1:ℂ) lam := by
    simpa only [Complex.ofReal_one,id_eq] using ((hasDerivAt_id lam).sub_const lam).ofReal_comp
  have hd' : HasDerivAt f v (((lam-lam:ℝ):ℂ)) := by simpa using hd
  simpa only [Function.comp_def,one_smul] using hd'.scomp lam ht

end SqrtDiffusion.Posterior
