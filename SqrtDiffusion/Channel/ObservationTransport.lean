import SqrtDiffusion.Channel.Posterior
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
lemma map_observation_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [SFinite ν] (κ : Kernel A B) [IsSFiniteKernel κ] (e : A ≃ᵐ A) :
    ν.map e ⊗ₘ κ.comap e.symm e.symm.measurable =
      (ν ⊗ₘ κ).map (fun p : A × B => (e p.1,p.2)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop))]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]
  apply lintegral_congr
  intro z
  simp only [Kernel.comap_apply, e.symm_apply_apply]
  rfl
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def noiseScaleEquiv (u : ℝ) : E ≃ᵐ E where
  toFun z := Real.exp (-u) • z
  invFun z := Real.exp u • z
  left_inv z := by simp [smul_smul, ← Real.exp_add]
  right_inv z := by simp [smul_smul, ← Real.exp_add]
  measurable_toFun := by change Measurable (fun z : E => Real.exp (-u) • z); fun_prop
  measurable_invFun := by change Measurable (fun z : E => Real.exp u • z); fun_prop
noncomputable def dataNoiseOutputLaw (μ : Measure E) (u : ℝ) : Measure E :=
  (μ.prod (stdGaussian E)).map (fun p => p.1 + Real.exp (-u) • p.2)
noncomputable def dataNoiseJointLaw (μ : Measure E) (u : ℝ) : Measure (E × E) :=
  (μ.prod (stdGaussian E)).map (fun p => (p.1 + Real.exp (-u) • p.2,p.1))
noncomputable def dataNoisePosterior (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : Kernel E E :=
  (posterior μ u).comap (noiseScaleEquiv u).symm (noiseScaleEquiv u).symm.measurable
instance dataNoisePosterior_isMarkov (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsMarkovKernel (dataNoisePosterior μ u) := by
  unfold dataNoisePosterior
  infer_instance
lemma dataNoiseOutputLaw_eq_map (μ : Measure E) (u : ℝ) :
    dataNoiseOutputLaw μ u = (outputLaw μ u).map (noiseScaleEquiv u) := by
  unfold dataNoiseOutputLaw outputLaw scaledOutput
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [noiseScaleEquiv, smul_add, smul_smul, ← Real.exp_add]
lemma dataNoiseJointLaw_eq_map (μ : Measure E) (u : ℝ) :
    dataNoiseJointLaw μ u = (jointLaw μ u).map (fun p => (noiseScaleEquiv u p.1,p.2)) := by
  rw [jointLaw_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  unfold dataNoiseJointLaw
  congr 1
  funext p
  simp [noiseScaleEquiv, smul_add, smul_smul, ← Real.exp_add]
lemma dataNoise_disintegration (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    dataNoiseOutputLaw μ u ⊗ₘ dataNoisePosterior μ u = dataNoiseJointLaw μ u := by
  rw [dataNoiseOutputLaw_eq_map, dataNoisePosterior, map_observation_compProd,
    posterior_disintegration, dataNoiseJointLaw_eq_map]
end SqrtDiffusion.Channel
