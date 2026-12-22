import SqrtDiffusion.Algorithm.NovemberGridActualReverseComparison
import SqrtDiffusion.Algorithm.V3KLAuxChain
import SqrtDiffusion.Algorithm.NovemberPaperKLInitialization
import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift

/-! Genuine initial-law plus conditional full-path entropy against the stationary OU law. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 850000

def occupationLocalPathKernel (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hT : 0≤T) : Kernel E (VectorPath 0 T ι) :=
  (reversePathKernel (a:=a) μ hD hm hη (le_add_of_nonneg_right hT)).map (localScorePath a T)

instance occupationLocalPathKernel_markov (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hT : 0≤T) : IsMarkovKernel (occupationLocalPathKernel (a:=a) μ hD hm hη hT) :=
  Kernel.IsMarkovKernel.map _ (measurable_localScorePath a T)

theorem occupationLocalPathKernel_apply (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hT : 0≤T) (z : E) :
    occupationLocalPathKernel (a:=a) μ hD hm hη hT z=localExactScoreLaw (s:=a) μ hD hm hη hT z :=
  Kernel.map_apply _ (measurable_localScorePath a T) z

theorem occupation_zero_prior_drift (η u : ℝ) (y : E) :
    reverseDrift (Measure.dirac (0:E)) η u y=-(η • y) := by
  have hz : posteriorMean (Measure.dirac (0:E)) u y=0 := by
    rw [posteriorMean_eq_integral,posterior_integral_eq_normalized]
    simp
  simp only [reverseDrift,hz,smul_zero,zero_sub]

theorem occupation_local_conditional_ou_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) (z : E) :
    klDiv (occupationLocalPathKernel (a:=a) μ hD hm hη.le hT z)
      (occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num)
        (by simp) hη.le hT z)≤
      ENNReal.ofReal (1/(4*η))*∫⁻w,pathDriftEnergy
        (fun u y => reverseDrift μ η (a+u) y)
        (fun _ y => -(η • y)) w ∂occupationLocalPathKernel (a:=a) μ hD hm hη.le hT z := by
  have hμ := memLp_prior_of_nn_moment μ hm
  have h0 : (∫⁻x : E,ENNReal.ofReal (‖x‖^2) ∂Measure.dirac (0:E))≤ENNReal.ofReal (0:ℝ) := by simp
  let geo : Icc (0:ℝ) T × E → ℝ × E := fun p => (a+p.1,p.2)
  have mg : Measurable geo :=
    (measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
  have hf : Measurable (fun p : Icc (0:ℝ) T × E => reverseDrift μ η (a+p.1) p.2) := by
    change Measurable ((Function.uncurry (reverseDrift μ η)) ∘ geo)
    exact (continuous_reverseDrift_joint μ hμ η).measurable.comp mg
  have hg : Measurable (fun p : Icc (0:ℝ) T × E => reverseDrift (Measure.dirac (0:E)) η (a+p.1) p.2) := by
    change Measurable ((Function.uncurry (reverseDrift (Measure.dirac (0:E)) η)) ∘ geo)
    exact (continuous_reverseDrift_joint (Measure.dirac (0:E))
      (memLp_prior_of_nn_moment _ h0) η).measurable.comp mg
  have h := drift_comparison_weak_solutions_relativeBorel hη hf hg
    (localExactDrift_locallyBounded μ hm a η T)
    (localExactDrift_locallyBounded (Measure.dirac (0:E)) h0 a η T)
    (localExactState_isWeak (s:=a) μ hD hm hη.le hT z)
    (localExactState_isWeak (s:=a) (Measure.dirac (0:E)) (by norm_num) h0 hη.le hT z)
  rw [localExactState_law,localExactState_law] at h
  simp only [occupation_zero_prior_drift] at h
  rw [occupationLocalPathKernel_apply,occupationLocalPathKernel_apply]
  exact h

theorem occupation_local_ou_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let K := occupationLocalPathKernel (a:=a) μ hD hm hη.le hT
    let O := occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη.le hT
    let en := pathDriftEnergy (h:=T) (fun u y => reverseDrift μ η (a+u) y) (fun _ y => -(η • y))
    klDiv (K ∘ₘ outputLaw μ a) (O ∘ₘ stdGaussian E)≤
      klDiv (outputLaw μ a) (stdGaussian E)+
      ENNReal.ofReal (1/(4*η))*(∫⁻w,en w ∂K ∘ₘ outputLaw μ a) := by
  intro K O en
  have hμ := memLp_prior_of_nn_moment μ hm
  let geo : ℝ × E → ℝ × E := fun p => (a+p.1,p.2)
  have mg : Measurable geo := (measurable_const.add measurable_fst).prodMk measurable_snd
  have hf : Measurable (Function.uncurry (fun u y => reverseDrift μ η (a+u) y)) := by
    change Measurable ((Function.uncurry (reverseDrift μ η)) ∘ geo)
    exact (measurable_reverseDrift_joint μ hμ η).comp mg
  have hg : Measurable (Function.uncurry (fun (_:ℝ) (y:E) => -(η • y))) := by fun_prop
  have hen : Measurable en := measurable_pathDriftEnergy _ _ hf hg
  have hc : Measurable (fun z => ENNReal.ofReal (1/(4*η))*(∫⁻w,en w ∂K z)) :=
    measurable_const.mul (hen.lintegral_kernel)
  have h := SqrtDiffusion.Algorithm.V3KL.Aux.klDiv_comp_le (outputLaw μ a) (stdGaussian E)
    K O _ hc (ae_of_all _ (occupation_local_conditional_ou_entropy μ hD hm hη hT))
  rw [lintegral_const_mul'' _ (hen.lintegral_kernel.aemeasurable)] at h
  change _≤_+ENNReal.ofReal (1/(4*η))*(∫⁻z,∫⁻w,en w ∂K z ∂outputLaw μ a) at h
  rw [← Measure.lintegral_bind K.aemeasurable hen.aemeasurable] at h
  exact h

theorem occupation_initial_gaussian_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D) (a : ℝ) :
    klDiv (outputLaw μ a) (stdGaussian E)≤ENNReal.ofReal ((exp a)^2*D/2) :=
  klDiv_scaledOutput_stdGaussian_le_secondMoment μ (exp a) hD hm

end DiffusionLower.CurrentManuscript
