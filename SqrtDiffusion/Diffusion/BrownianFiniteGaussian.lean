import SqrtDiffusion.Diffusion.BrownianPartialGaussian
import SqrtDiffusion.Diffusion.BrownianDyadicCovariance
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

/-! # Explicit finite Gaussian law, with arbitrary and repeated labels -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def minMatrix (t : ι → ℝ) : Matrix ι ι ℝ := fun i j => min (t i) (t j)

omit [DecidableEq ι] in
theorem minMatrix_posSemidef (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (minMatrix t).PosSemidef := by
  have he : minMatrix t = Matrix.of (fun i j =>
      volume.real (Set.Icc 0 (t i) ∩ Set.Icc 0 (t j))) := by
    ext i j
    simp [minMatrix,Set.Icc_inter_Icc,Real.volume_real_Icc,ht i,ht j]
  rw [he]
  exact posSemidef_matrix_measure_inter (fun _ => measurableSet_Icc)
    (fun _ => isCompact_Icc.measure_ne_top)

theorem gaussian_vector_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) μ) (hS : S.PosSemidef)
    (hm : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hc : ∀ i j, cov[X i,X j;μ] = S i j) :
    μ.map (fun ω => toLp 2 (fun i => X i ω)) = multivariateGaussian 0 S := by
  have hG := hX.toLp_pi 2
  have := hG.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian,integral_map hG.aemeasurable
      (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι => x) _ from by fun_prop)]
    apply PiLp.ext
    intro i
    rw [eval_integral_piLp (fun j => (hX.eval j).integrable)]
    exact hm i
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis
    intro i j
    simp only [ContinuousLinearMap.toBilinForm_apply,OrthonormalBasis.coe_toBasis]
    rw [covarianceBilin_apply_basisFun (fun i => (hX.eval i).memLp_two),hc,
      covarianceBilin_multivariateGaussian hS]
    simp

theorem dyadicValues_law (m : ℕ) (r : ι → Fin (2^m+1)) :
    seedMeasure.map (fun ω => toLp 2 (fun i => dyadicValue m ω (r i).val)) =
      multivariateGaussian 0 (minMatrix (fun i => gridPoint m (r i).val)) := by
  apply gaussian_vector_law
    (partialValues_hasGaussianLaw m (fun i => gridPoint m (r i).val))
    (minMatrix_posSemidef _ (fun _ => gridPoint_nonneg _ _))
  · intro i
    exact partialValue_mean m (gridPoint m (r i).val)
  · intro i j
    exact dyadicCov_eq_min_time m (r i) (r j)

theorem series_gridValues_law (m : ℕ) (r : ι → Fin (2^m+1)) :
    seedMeasure.map (fun ω => toLp 2 (fun i => seriesPath ω (gridTime m (r i)))) =
      multivariateGaussian 0 (minMatrix (fun i => gridPoint m (r i).val)) := by
  rw [← dyadicValues_law m r]
  apply Measure.map_congr
  filter_upwards [ae_summable_levelPath] with ω hω
  congr 1
  funext i
  exact seriesPath_gridTime m ω hω (r i)

end SqrtDiffusion.Diffusion.Brownian
