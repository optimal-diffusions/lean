import SqrtDiffusion.Diffusion.ContinuousPathModulus
import SqrtDiffusion.Diffusion.ResamplingNodeMoments

/-! # Actual Brownian moduli under the original finite resampling experiments

The whole original base-path map is preserved. We transport its genuine fixed-law
integrals and strict tails before taking a limit on the varying history carriers.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian
open scoped Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" => VectorPath a b ι
local notation "History" => RecordedHistory (E × Path) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Genuine integrability is derived from the existing whole-path Brownian L2 law. -/
theorem integrable_resamplingPathModulus (eta : ℝ) (hab : a ≤ b) (n : ℕ) (delta : ℝ) :
    Integrable (fun h : History (2^n) => continuousPathModulus delta (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h))
      (dyadicResamplingHistoryLaw prior eta hab n (2^n)) :=
by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab n (2^n)) := by
    unfold dyadicResamplingHistoryLaw
    infer_instance
  have hi : Integrable (fun h : History (2^n) => ‖resamplingBasePath (2^n) h‖)
      (dyadicResamplingHistoryLaw prior eta hab n (2^n)) :=
    ((memLp_resamplingBasePath prior eta hab n).integrable (by norm_num)).norm
  apply (hi.const_mul 2).mono'
    ((continuous_continuousPathModulus delta).measurable.comp (measurable_resamplingBasePath _)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun h => by
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (continuousPathModulus_nonneg _ _)]
    exact continuousPathModulus_le_two_norm _ _)

theorem integral_resamplingPathModulus (eta : ℝ) (hab : a ≤ b) (n : ℕ) (delta : ℝ) :
    (∫ h : History (2^n), continuousPathModulus delta (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h)
      ∂dyadicResamplingHistoryLaw prior eta hab n (2^n)) =
      ∫ B : Path, continuousPathModulus delta B ∂vectorPathLaw hab ι := by
  rw [← resamplingBasePath_law prior eta hab n]
  rw [integral_map (measurable_resamplingBasePath (ι := ι) (a := a) (b := b) _).aemeasurable
    (continuous_continuousPathModulus delta).measurable.aestronglyMeasurable]

theorem tendsto_integral_resamplingPathModulus (eta : ℝ) (hab : a ≤ b) :
    Tendsto (fun n => ∫ h : History (2^n),
      continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h)
      ∂dyadicResamplingHistoryLaw prior eta hab n (2^n)) atTop (𝓝 0) := by
  simp_rw [integral_resamplingPathModulus]
  exact tendsto_integral_brownianPathModulus hab (tendsto_dyadicMeshWidth a b)

/-- The actual strict event is jointly measurable on each genuine finite history carrier. -/
theorem measurableSet_resamplingPathModulus (n : ℕ) (epsilon : ℝ) :
    MeasurableSet {h : History (2^n) | epsilon <
      continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h)} := by
  exact measurableSet_lt measurable_const
    ((continuous_continuousPathModulus _).measurable.comp (measurable_resamplingBasePath (ι := ι) (a := a) (b := b) _))

/-- Actual preserved-base transport, not an assumed common-space convergence statement. -/
theorem tendsto_measureReal_resamplingPathModulus (eta : ℝ) (hab : a ≤ b)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab n (2^n)).real
      {h | epsilon < continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h)})
      atTop (𝓝 0) := by
  have he (n : ℕ) : (dyadicResamplingHistoryLaw prior eta hab n (2^n)).real
      {h | epsilon < continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (ι := ι) (a := a) (b := b) (2^n) h)} =
      (vectorPathLaw hab ι).real {B | epsilon < continuousPathModulus (dyadicMeshWidth a b n) B} := by
    rw [← resamplingBasePath_law prior eta hab n]
    exact (map_measureReal_apply (measurable_resamplingBasePath (ι := ι) (a := a) (b := b) _)
      (measurableSet_lt measurable_const (continuous_continuousPathModulus _).measurable)).symm
  simp_rw [he]
  exact tendsto_measureReal_continuousPathModulus _
    ((memLp_vectorPath_two (ι := ι) hab).integrable (by norm_num)).norm
    (tendsto_dyadicMeshWidth a b) hepsilon

end SqrtDiffusion.Diffusion
