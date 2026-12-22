import SqrtDiffusion.CurrentMatching.Observation.KernelTests
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The standard reverse transition has the extra-observation formula at every
starting point, including equal times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Observation
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Oracle
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem volume_absolutelyContinuous_outputLaw (u : ℝ) :
    (volume : Measure E)≪outputLaw prior u := by
  rw [outputLaw_eq_withDensity]
  apply withDensity_absolutelyContinuous'
  · exact ((measurable_outputDensity prior).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
  · exact Filter.Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr (outputDensity_pos prior u x)).ne')

theorem reverseTransitionKernel_one_eq_localizationKernel_pos {D s u : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) (hsu : s<u) (x : E) :
    reverseTransitionKernel prior hD hm (zero_le_one : (0:ℝ)≤1) hsu.le x=
      localizationKernel prior s (Real.exp (2*(u-s))-1) x := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hAE : (fun z => ∫ y,g y ∂reverseTransitionKernel prior hD hm (zero_le_one : (0:ℝ)≤1) hsu.le z)=ᵐ[outputLaw prior s]
      fun z => ∫ y,g y ∂localizationKernel prior s (Real.exp (2*(u-s))-1) z := by
    filter_upwards [SqrtDiffusion.Algorithm.V3KL.Aux.reverseTransitionKernel_one_ae_eq_localizationKernel prior hD hm hsu] with z hz
    rw [hz]
  have H:=MeasureTheory.Measure.eq_of_ae_eq ((volume_absolutelyContinuous_outputLaw prior s).ae_eq hAE)
    (continuous_reverseTransition_test prior hD hm (zero_le_one : (0:ℝ)≤1) hsu.le g)
    (continuous_localization_test prior (memLp_prior_of_nn_moment prior hm) s (Real.exp (2*(u-s))-1) g)
  exact congrFun H x

theorem localizationKernel_zero (u : ℝ) (x : E) : localizationKernel prior u 0 x=Measure.dirac x := by
  rw [localizationKernel_apply]
  have he : (fun p : E × E => coupledQuery u 0 x p.1 p.2)=(fun _ => x) := by
    funext p
    simp [coupledQuery,estimateQuery,queryScale]
  rw [he,Measure.map_const,measure_univ,one_smul]

theorem reverseTransitionKernel_one_eq_localizationKernel {D s u : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) (hsu : s≤u) (x : E) :
    reverseTransitionKernel prior hD hm (zero_le_one : (0:ℝ)≤1) hsu x=
      localizationKernel prior s (Real.exp (2*(u-s))-1) x := by
  rcases lt_or_eq_of_le hsu with hlt | heq
  · exact reverseTransitionKernel_one_eq_localizationKernel_pos prior hD hm hlt x
  · subst u
    simp only [sub_self,mul_zero,Real.exp_zero,sub_self,reverseTransitionKernel_singleton,Kernel.id_apply]
    exact (localizationKernel_zero prior s x).symm

theorem reverseTransition_extraObservation {D s u : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) (hsu : s≤u) (x : E) :
    reverseTransitionKernel prior hD hm (zero_le_one : (0:ℝ)≤1) hsu x=
      ((posterior prior s x).prod (stdGaussian E)).map
        (fun p => coupledQuery s (Real.exp (2*(u-s))-1) x p.1 p.2) := by
  rw [reverseTransitionKernel_one_eq_localizationKernel prior hD hm hsu x,localizationKernel_apply]

end SqrtDiffusion.CurrentMatching.Observation
