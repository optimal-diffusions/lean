import SqrtDiffusion.Diffusion.BrownianTimeCharFun

/-! # Full finite-dimensional laws of the constructed continuous path

Labels may repeat, and the empty finite family is included. Identification uses
bounded characteristic-function convergence and finite-measure uniqueness.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Filter Set
open scoped RealInnerProductSpace BigOperators Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem seriesValues_law (t : ι → Icc (0:ℝ) 1) :
    seedMeasure.map (seriesValues t) =
      multivariateGaussian 0 (minMatrix (fun i => (t i).val)) := by
  apply Measure.ext_of_charFun
  funext v
  have h := tendsto_charFun_seriesValues t v
  have hg (m : ℕ) : seedMeasure.map (seriesValues (fun i => dyadicTime m (t i))) =
      multivariateGaussian 0 (minMatrix (fun i => (dyadicTime m (t i)).val)) :=
    series_gridValues_law m (fun i => dyadicIndex m (t i))
  simp_rw [hg] at h
  have hform (u : ι → Icc (0:ℝ) 1) :
      charFun (multivariateGaussian 0 (minMatrix (fun i => (u i).val))) v =
      Complex.exp (-(v ⬝ᵥ minMatrix (fun i => (u i).val) *ᵥ v : ℝ) / 2) := by
    rw [charFun_multivariateGaussian (minMatrix_posSemidef _ (fun i => (u i).property.1))]
    simp [neg_div]
  have hc : Continuous (fun z : ι → ℝ =>
      Complex.exp (-(v ⬝ᵥ minMatrix z *ᵥ v : ℝ) / 2)) := by
    unfold minMatrix Matrix.mulVec dotProduct
    fun_prop
  have ht : Tendsto (fun m => fun i => (dyadicTime m (t i)).val) atTop
      (𝓝 (fun i => (t i).val)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_dyadicTime_val (t i))
  have h' := hc.continuousAt.tendsto.comp ht
  simp_rw [hform] at h ⊢
  exact tendsto_nhds_unique h h'

theorem unitPathLaw_finite_values (t : ι → Icc (0:ℝ) 1) :
    unitPathLaw.map (fun w => toLp 2 (fun i => w (t i))) =
      multivariateGaussian 0 (minMatrix (fun i => (t i).val)) := by
  rw [unitPathLaw,Measure.map_map]
  · exact seriesValues_law t
  · exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
      (Measurable.of_eval (fun i => ContinuousMap.measurable_eval (t i)))
  · exact measurable_seriesPath

end SqrtDiffusion.Diffusion.Brownian
