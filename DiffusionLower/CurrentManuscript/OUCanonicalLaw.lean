import DiffusionLower.CurrentManuscript.OUPhysicalEntropy

/-! The OU path-entropy bound for the literal product-Brownian canonical experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 750000

theorem occupation_actual_path_comp (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (ν : Measure E) [IsProbabilityMeasure ν] :
    reversePathKernel μ hD hm hη hab ∘ₘ ν=
      (ν.prod (vectorPathLaw hab ι)).map (reverseSolutionPath μ hD hm hη hab) := by
  apply Measure.ext_of_lintegral
  intro g mg
  have mr := measurable_reverseSolutionPath μ hD hm hη hab
  rw [Measure.lintegral_bind (reversePathKernel μ hD hm hη hab).aemeasurable mg.aemeasurable,
    lintegral_map mg mr,
    lintegral_prod (fun p : E × VectorPath a b ι => g (reverseSolutionPath μ hD hm hη hab p))
      (mg.comp mr).aemeasurable]
  apply lintegral_congr
  intro z
  rw [reversePathKernel_apply]
  have mz : Measurable (fun w : VectorPath a b ι => reverseSolutionPath μ hD hm hη hab (z,w)) := by
    change Measurable ((reverseSolutionPath μ hD hm hη hab) ∘ (fun w => (z,w)))
    exact mr.comp measurable_prodMk_left
  exact lintegral_map mg mz

theorem occupation_mean_energy_clock (μ : Measure E) [IsProbabilityMeasure μ]
    (a T : ℝ) (hT : 0≤T) :
    (∫u in Icc (0:ℝ) T,∫z,‖posteriorMean μ (a+u) z‖^2 ∂outputLaw μ (a+u))=
      ∫u in a..(a+T),∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
  simpa only [add_zero] using intervalIntegral.integral_comp_add_left
    (a:=0) (b:=T) (fun u => ∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u) a

theorem occupation_actual_ou_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let hab : a≤a+T := le_add_of_nonneg_right hT
    let P := ((outputLaw μ a).prod (vectorPathLaw hab ι)).map
      (reverseSolutionPath μ hD hm hη.le hab)
    let O := ((stdGaussian E).prod (vectorPathLaw hab ι)).map
      (reverseSolutionPath (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη.le hab)
    klDiv P O≤klDiv (outputLaw μ a) (stdGaussian E)+
      ENNReal.ofReal ((1+η)^2/(4*η)*(∫u in a..(a+T),
        ∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u)) ∧ klDiv P O≠∞ := by
  intro hab P O
  have hh := occupation_absolute_ou_entropy (a:=a) μ hD hm hη hT
  have hf := occupation_absolute_ou_entropy_finite (a:=a) μ hD hm hη hT
  dsimp only at hh hf
  rw [occupation_actual_path_comp,occupation_actual_path_comp,occupation_mean_energy_clock μ a T hT] at hh
  rw [occupation_actual_path_comp,occupation_actual_path_comp] at hf
  exact ⟨hh,hf⟩

end DiffusionLower.CurrentManuscript
