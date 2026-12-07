import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Joint parameter/start measurability of the actual auxiliary segment and Jacobian -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hp : MemLp id 2 prior) (hJ : 2≤J) (s h Cstar : ℝ) (k : Fin J × HullIndex J)
include hp

theorem continuous_coarseAuxiliarySegment_joint :
    Continuous (fun p : ℝ×EuclideanSpace ℝ ι => coarseAuxiliarySegment prior hJ s h Cstar k p.1 p.2) :=
  ((continuous_eulerMap prior hp s (3*h)).comp continuous_snd).add
    (continuous_fst.smul ((continuous_coarseAuxPerturbation prior hJ s h Cstar hp k).comp continuous_snd))

theorem measurable_coarseAuxiliarySegment_joint :
    Measurable (fun p : ℝ×EuclideanSpace ℝ ι => coarseAuxiliarySegment prior hJ s h Cstar k p.1 p.2) :=
  (continuous_coarseAuxiliarySegment_joint prior hp hJ s h Cstar k).measurable

theorem measurable_coarseAuxiliarySegmentDeriv_joint :
    Measurable (fun p : ℝ×EuclideanSpace ℝ ι => coarseAuxiliarySegmentDeriv prior hJ s h Cstar k p.1 p.2) := by
  have hm := measurable_fderiv_with_param (𝕜 := ℝ)
    (f := coarseAuxiliarySegment prior hJ s h Cstar k)
    (continuous_coarseAuxiliarySegment_joint prior hp hJ s h Cstar k)
  convert hm using 1
  funext p
  exact (hasFDerivAt_coarseAuxiliarySegment prior hJ s h Cstar hp k p.1 p.2).fderiv.symm

theorem measurable_coarseAuxiliarySegment (θ : ℝ) :
    Measurable (coarseAuxiliarySegment prior hJ s h Cstar k θ) :=
  (measurable_coarseAuxiliarySegment_joint prior hp hJ s h Cstar k).comp (measurable_const.prodMk measurable_id)

theorem measurable_coarseAuxiliarySegmentDeriv (θ : ℝ) :
    Measurable (coarseAuxiliarySegmentDeriv prior hJ s h Cstar k θ) := by
  have hm : Measurable (fderiv ℝ (coarseAuxiliarySegment prior hJ s h Cstar k θ)) := measurable_fderiv ℝ _
  convert hm using 1
  funext x
  exact (hasFDerivAt_coarseAuxiliarySegment prior hJ s h Cstar hp k θ x).fderiv.symm

end SqrtDiffusion.Algorithm.Execution
