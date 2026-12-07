import SqrtDiffusion.November.FrozenOccupationStein

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ProbabilityTheory
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι

/-- Joint time-indexed slice of independent reverse noise and Gaussian channel output. -/
def frozenOccupationKernel (P : Measure Ω) (prior : Measure E) : Kernel ℝ (Ω × E) :=
  Kernel.const ℝ P ×ₖ ((Kernel.id ×ₖ Kernel.const ℝ (prior.prod (stdGaussian E))).map
    (fun p : ℝ × E × E ↦ exp p.1 • p.2.1 + p.2.2))

theorem frozenOccupationKernel_apply (P : Measure Ω) [IsProbabilityMeasure P]
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    frozenOccupationKernel P prior u = P.prod (outputLaw prior u) := by
  rw [frozenOccupationKernel, Kernel.prod_apply, Kernel.const_apply,
    Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance frozenOccupationKernel_markov (P : Measure Ω) [IsProbabilityMeasure P] (prior : Measure E)
    [IsProbabilityMeasure prior] : IsMarkovKernel (frozenOccupationKernel P prior) :=
  ⟨fun u ↦ by rw [frozenOccupationKernel_apply]; infer_instance⟩

private def noiseMoment (prior : Measure E) [IsProbabilityMeasure prior] (n : ℕ) (p : ℝ × E) : ℝ :=
  ∫ x, ‖p.2-exp p.1 • x‖^n ∂posterior prior p.1 p.2

private theorem measurable_noiseMoment (prior : Measure E) [IsProbabilityMeasure prior] (n : ℕ) :
    Measurable (noiseMoment prior n) :=
  measurable_posterior_integral prior (f := fun p : (ℝ × E) × E ↦ ‖p.1.2-exp p.1.1 • p.2‖^n)
    ((measurable_fst.snd.sub (measurable_fst.fst.exp.smul measurable_snd)).norm.pow_const n)

private theorem frozen_noise_norm_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (prior : Measure E) [IsProbabilityMeasure prior] (n : ℕ) (u : ℝ) :
    (∫ y : Ω × E, ‖noiseMoment prior n (u,y.2)‖ ∂frozenOccupationKernel P prior u) =
      ∫ g : E, ‖g‖^n ∂stdGaussian E := by
  have pos z : 0 ≤ noiseMoment prior n (u,z) := integral_nonneg (fun x ↦ pow_nonneg (norm_nonneg _) n)
  rw [frozenOccupationKernel_apply,integral_fun_snd (fun z ↦ ‖noiseMoment prior n (u,z)‖)]
  rw [show P.real Set.univ = 1 by simp [Measure.real],one_smul]
  calc
    _ = ∫ z, noiseMoment prior n (u,z) ∂outputLaw prior u :=
      integral_congr_ae (ae_of_all _ fun z ↦ Real.norm_of_nonneg (pos z))
    _ = _ := integral_posterior_noise_moment prior u n

/-- Time-integrability of every posterior noise moment over any finite time measure
under the concrete frozen channel. Its slice norm integral is a fixed Gaussian moment. -/
theorem integrable_frozen_noise_moment (T : Measure ℝ) [IsFiniteMeasure T]
    (P : Measure Ω) [IsProbabilityMeasure P] (prior : Measure E) [IsProbabilityMeasure prior] (n : ℕ) :
    Integrable (fun p : ℝ × Ω × E ↦ ∫ x, ‖p.2.2 - exp p.1 • x‖^n ∂posterior prior p.1 p.2.2)
      (T ⊗ₘ frozenOccupationKernel P prior) := by
  let f := fun p : ℝ × Ω × E ↦ noiseMoment prior n (p.1,p.2.2)
  have m : Measurable f := (measurable_noiseMoment prior n).comp (measurable_fst.prodMk measurable_snd.snd)
  change Integrable f _
  apply (Measure.integrable_compProd_iff m.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun u ↦ by
      rw [frozenOccupationKernel_apply]
      exact (integrable_posterior_noise_moment prior u n).comp_snd P
  · apply (integrable_const (∫ g : E, ‖g‖^n ∂stdGaussian E)).congr
    exact ae_of_all _ fun u ↦ (frozen_noise_norm_integral P prior n u).symm

/-- Under the frozen joint law, covariance energy, posterior Fisher information
and trace are time-space integrable for any finite time measure. -/
theorem integrable_frozen_stein_fields (T : Measure ℝ) [IsFiniteMeasure T]
    (P : Measure Ω) [IsProbabilityMeasure P] (prior : Measure E) [IsProbabilityMeasure prior] :
    let μ := T ⊗ₘ frozenOccupationKernel P prior
    Integrable (fun p : ℝ × Ω × E ↦ covarianceEnergy prior p.1 p.2.2) μ ∧
    Integrable (fun p : ℝ × Ω × E ↦ posteriorFisherInformation prior p.1 p.2.2) μ ∧
    Integrable (fun p : ℝ × Ω × E ↦ operatorTrace (posteriorCovariance prior p.1 p.2.2)) μ := by
  intro μ
  have h4 := integrable_frozen_noise_moment T P prior 4
  have h2 := integrable_frozen_noise_moment T P prior 2
  have m : Measurable (fun p : ℝ × Ω × E ↦ (p.1,p.2.2)) := measurable_fst.prodMk measurable_snd.snd
  have c : Continuous (fun C : E →L[ℝ] E ↦ operatorTrace (C.comp C)) := by fun_prop
  refine ⟨((h4.const_mul ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖).mono'
      (c.measurable.comp ((measurable_posteriorCovariance prior).comp m)).aestronglyMeasurable ?_), ?_, ?_⟩
  · filter_upwards with p
    refine (norm_covarianceEnergy_le prior p.1 p.2.2).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (operatorTrace (ι := ι))))
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorCovariance_le_trace prior _ _) 2).trans
      (trace_posteriorCovariance_sq_le_noise_fourth prior _ _)
  · apply (h4.const_mul 10).mono' ((measurable_posteriorFisherInformation prior).comp m).aestronglyMeasurable
    filter_upwards with p
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (posteriorFisherInformation_nonneg prior _ _)]
    exact posteriorFisherInformation_le_noise_fourth prior _ _
  · apply h2.mono' ((measurable_trace_posteriorCovariance prior).comp m).aestronglyMeasurable
    filter_upwards with p
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (trace_posteriorCovariance_nonneg prior _ _)]
    exact trace_posteriorCovariance_le_noise_sq prior _ _

end SqrtDiffusion.November
