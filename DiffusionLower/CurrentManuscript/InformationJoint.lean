import DiffusionLower.CurrentManuscript.InformationNormalizer
import SqrtDiffusion.Channel.OperatorMomentBounds
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The actual Gaussian-channel joint density and its integrable logarithm. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 200000

def channelMutualInformation (μ : Measure E) (u : ℝ) : ℝ≥0∞ :=
  InformationTheory.klDiv (jointLaw μ u) ((outputLaw μ u).prod μ)

theorem measurable_information_density (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (fun p : E × E => posteriorLogDensity μ u p.1 p.2) := by
  let a : E → ℝ × E := fun z => (u,z)
  have ha : Measurable a := (measurable_const (a:=u)).prodMk (measurable_id (α:=E))
  have hN : Measurable (fun z : E => normalizer μ u z) := by
    change Measurable ((fun p : ℝ × E => normalizer μ p.1 p.2) ∘ a)
    exact (measurable_normalizer μ).comp ha
  have hR : Measurable (fun p : E × E => -‖p.1-exp u • p.2‖^2/2) := by fun_prop
  have hNc : Measurable (fun p : E × E => log (normalizer μ u p.1)) :=
    hN.log.comp (measurable_fst : Measurable (Prod.fst : E × E → E))
  exact hR.sub hNc

theorem channel_joint_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    jointLaw μ u=((outputLaw μ u).prod μ).withDensity
      (fun p : E × E => ENNReal.ofReal (exp (posteriorLogDensity μ u p.1 p.2))) := by
  let g : E → E → ℝ≥0∞ := fun z x => ENNReal.ofReal (exp (posteriorLogDensity μ u z x))
  have hg : Measurable (Function.uncurry g) := (measurable_information_density μ u).exp.ennreal_ofReal
  have hkernel : posterior μ u=(Kernel.const E μ).withDensity g := by
    ext z B
    rw [Kernel.withDensity_apply _ hg]
    exact congrArg (fun ν : Measure E => ν B) (posterior_eq_withDensity_exp_log μ u z)
  let _ : IsMarkovKernel ((Kernel.const E μ).withDensity g) := by rw [← hkernel]; infer_instance
  rw [← posterior_disintegration,hkernel,Measure.compProd_withDensity hg,Measure.compProd_const]

theorem channel_joint_absolutelyContinuous (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    jointLaw μ u ≪ (outputLaw μ u).prod μ := by
  rw [channel_joint_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem integrable_channel_information_density (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    Integrable (fun p : E × E => posteriorLogDensity μ u p.1 p.2) (jointLaw μ u) := by
  have hG : Integrable (fun x : E => ‖x‖^2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ:=stdGaussian E)).integrable_norm_pow'
  have hR := integrable_joint_noise μ u (by fun_prop : StronglyMeasurable (fun x : E => ‖x‖^2)) hG
  have hN := integrable_joint_output_function μ u
    (((measurable_normalizer μ).comp (measurable_const.prodMk measurable_id)).log).stronglyMeasurable
    (integrable_information_log_normalizer μ hμ u)
  change Integrable (fun p : E × E => log (normalizer μ u p.1)) (jointLaw μ u) at hN
  exact (hR.neg.div_const 2).sub hN

theorem integral_channel_information_density (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (∫p : E × E,posteriorLogDensity μ u p.1 p.2 ∂jointLaw μ u)=
      -(Fintype.card ι:ℝ)/2-(∫z,log (normalizer μ u z) ∂outputLaw μ u) := by
  have hG : Integrable (fun x : E => ‖x‖^2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ:=stdGaussian E)).integrable_norm_pow'
  have hR := integrable_joint_noise μ u (by fun_prop : StronglyMeasurable (fun x : E => ‖x‖^2)) hG
  have hN := integrable_joint_output_function μ u
    (((measurable_normalizer μ).comp (measurable_const.prodMk measurable_id)).log).stronglyMeasurable
    (integrable_information_log_normalizer μ hμ u)
  change Integrable (fun p : E × E => log (normalizer μ u p.1)) (jointLaw μ u) at hN
  have hRsq : (∫p : E × E,‖p.1-exp u • p.2‖^2 ∂jointLaw μ u)=(Fintype.card ι:ℝ) := by
    rw [jointLaw_eq_map,integral_map (by fun_prop) (by fun_prop)]
    simp only [add_sub_cancel_left]
    rw [integral_fun_snd (μ:=μ) (ν:=stdGaussian E) (fun x : E => ‖x‖^2)]
    simp only [probReal_univ,one_smul,integral_norm_sq_stdGaussian]
  have hNint : (∫p : E × E,log (normalizer μ u p.1) ∂jointLaw μ u)=
      ∫z,log (normalizer μ u z) ∂outputLaw μ u := by
    rw [← posterior_disintegration]
    rw [Measure.integral_compProd (by rwa [posterior_disintegration] :
      Integrable (fun p : E × E => log (normalizer μ u p.1)) (outputLaw μ u ⊗ₘ posterior μ u))]
    simp only [integral_const,probReal_univ,one_smul]
  change (∫p : E × E,-‖p.1-exp u • p.2‖^2/2-log (normalizer μ u p.1) ∂jointLaw μ u)=_
  rw [integral_sub (f := fun p : E × E => -‖p.1-exp u • p.2‖^2/2)
    (g := fun p : E × E => log (normalizer μ u p.1)) (hR.neg.div_const 2) hN,
    integral_div,integral_neg,hRsq,hNint]

end DiffusionLower.CurrentManuscript
