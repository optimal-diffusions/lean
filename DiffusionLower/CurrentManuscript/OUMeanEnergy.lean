import DiffusionLower.CurrentManuscript.OUConditionalEntropy
import SqrtDiffusion.CurrentMatching.Stopped.MeanEnergy
import SqrtDiffusion.Algorithm.V3SamplerTransition

/-! The actual conditional reverse mixture has finite OU drift-difference energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Diffusion.ProgressiveAverage
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 850000

private theorem measurable_mean_square (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (fun z : E => ‖posteriorMean μ u z‖^2) := by
  have mz : Measurable (fun z : E => posteriorMean μ u z) := by
    change Measurable ((fun p : ℝ × E => posteriorMean μ p.1 p.2) ∘ (fun z : E => (u,z)))
    exact (measurable_posteriorMean μ).comp (measurable_const.prodMk measurable_id)
  exact mz.norm.pow_const 2

theorem occupation_local_marginal (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T u : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0≤η) (hT : 0≤T) (hu : u∈Icc (0:ℝ) T) :
    ((occupationLocalPathKernel (a:=a) μ hD hm hη hT) ∘ₘ outputLaw μ a).map
      (fun w => forcingExtension hT w u)=outputLaw μ (a+u) := by
  have hev : Measurable (fun w : VectorPath 0 T ι => forcingExtension hT w u) :=
    (measurable_forcingExtension_eval hT).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_comp _ _ hev]
  have hk : (occupationLocalPathKernel (a:=a) μ hD hm hη hT).map
      (fun w => forcingExtension hT w u)=reverseTransitionKernel μ hD hm hη
        (show a≤a+u by linarith [hu.1]) := by
    ext z A hA
    rw [Kernel.map_apply _ hev,occupationLocalPathKernel_apply,
      localExactScoreLaw_eval μ hD hm hη hT le_rfl hu,
      panelTrAll_eq μ hD hm hη (show a≤a+u by linarith [hu.1]) (by linarith [hu.2])]
  rw [hk,reverseTransitionKernel_channel_transport]

theorem occupation_mean_energy_measurable (μ : Measure E) [IsProbabilityMeasure μ]
    :
    Measurable (fun u => ∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u) := by
  let geo : ℝ × (E × E) → ℝ × E := fun p => (p.1,exp p.1 • p.2.1+p.2.2)
  have mg : Measurable geo := by dsimp [geo]; fun_prop
  have mf : Measurable (fun p : ℝ × (E × E) => ‖posteriorMean μ p.1 (exp p.1 • p.2.1+p.2.2)‖^2) := by
    change Measurable ((fun p : ℝ × E => ‖posteriorMean μ p.1 p.2‖^2) ∘ geo)
    exact ((measurable_posteriorMean μ).norm.pow_const 2).comp mg
  have he : (fun u => ∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u)=
      fun u => ∫p : E × E,‖posteriorMean μ u (exp u • p.1+p.2)‖^2 ∂μ.prod (stdGaussian E) := by
    funext u
    unfold outputLaw scaledOutput
    exact integral_map (φ:=fun p : E × E => exp u • p.1+p.2) (by fun_prop)
      (f:=fun z : E => ‖posteriorMean μ u z‖^2) (measurable_mean_square μ u).aestronglyMeasurable
  rw [he]
  exact mf.stronglyMeasurable.integral_prod_right'.measurable

theorem occupation_mean_energy_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} :
    IntegrableOn (fun u => ∫z,‖posteriorMean μ u z‖^2 ∂outputLaw μ u) (Icc a b) := by
  apply Integrable.of_bound (occupation_mean_energy_measurable μ).aestronglyMeasurable
    (exp (2*b)*(∫x,‖x‖^2 ∂μ))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  apply (SqrtDiffusion.CurrentMatching.Stopped.integral_posteriorMean_norm_sq_le μ hμ u).trans
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [hu.2]))
    (integral_nonneg fun _ => sq_nonneg _)

theorem occupation_ou_mean_energy {T : ℝ} {P : Measure (VectorPath 0 T ι)} [IsProbabilityMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {a η : ℝ} (hT : 0≤T)
    (law : ∀u∈Icc (0:ℝ) T,P.map (fun w => forcingExtension hT w u)=outputLaw μ (a+u)) :
    let en := pathDriftEnergy (h:=T) (fun u y => reverseDrift μ η (a+u) y) (fun _ y => -(η • y))
    (∫⁻w,en w ∂P)=ENNReal.ofReal ((1+η)^2*
      ∫u in Icc (0:ℝ) T,∫z,‖posteriorMean μ (a+u) z‖^2 ∂outputLaw μ (a+u)) := by
  intro en
  let F : ℝ × VectorPath 0 T ι → ℝ := fun p =>
    ‖posteriorMean μ (a+p.1) (forcingExtension hT p.2 p.1)‖^2
  have mGeo : Measurable (fun p : ℝ × VectorPath 0 T ι =>
      (a+p.1,forcingExtension hT p.2 p.1)) :=
    (measurable_const.add measurable_fst).prodMk (measurable_forcingExtension_eval hT)
  have mF : Measurable F := by
    change Measurable ((fun p : ℝ × E => ‖posteriorMean μ p.1 p.2‖^2) ∘
      (fun p : ℝ × VectorPath 0 T ι => (a+p.1,forcingExtension hT p.2 p.1)))
    exact ((measurable_posteriorMean μ).norm.pow_const 2).comp mGeo
  have mZ u : Measurable (fun w : VectorPath 0 T ι => forcingExtension hT w u) :=
    (measurable_forcingExtension_eval hT).comp (measurable_const.prodMk measurable_id)
  have hRow u (hu : u∈Icc (0:ℝ) T) :
      (∫w,F (u,w) ∂P)=∫z,‖posteriorMean μ (a+u) z‖^2 ∂outputLaw μ (a+u) := by
    dsimp only [F]
    rw [← law u hu]
    exact (integral_map (mZ u).aemeasurable
      (f:=fun z : E => ‖posteriorMean μ (a+u) z‖^2) (measurable_mean_square μ (a+u)).aestronglyMeasurable).symm
  have hRowInt u (hu : u∈Icc (0:ℝ) T) : Integrable (fun w => F (u,w)) P := by
    have hi := (SqrtDiffusion.CurrentMatching.Stopped.memLp_posteriorMean_output μ hμ (a+u)).integrable_norm_pow'
    rw [← law u hu] at hi
    exact hi.comp_measurable (mZ u)
  have hn p : 0≤F p := sq_nonneg _
  have hTime := ae_restrict_mem (μ:=volume) (s:=Icc (0:ℝ) T) measurableSet_Icc
  have hProd : Integrable F ((volume.restrict (Icc (0:ℝ) T)).prod P) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).2
    refine ⟨hTime.mono (fun u hu => hRowInt u hu),?_⟩
    apply Integrable.of_bound
      (mF.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (exp (2*(a+T))*(∫x,‖x‖^2 ∂μ))
    filter_upwards [hTime] with u hu
    simp_rw [Real.norm_of_nonneg (hn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun w => hn (u,w)),hRow u hu]
    apply (SqrtDiffusion.CurrentMatching.Stopped.integral_posteriorMean_norm_sq_le μ hμ (a+u)).trans
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [hu.2]))
      (integral_nonneg fun _ => sq_nonneg _)
  have hEn w : en w=(ENNReal.ofReal ((1+η)^2))*(∫⁻u in Icc (0:ℝ) T,ENNReal.ofReal (F (u,w))) := by
    dsimp only [en,pathDriftEnergy]
    rw [← lintegral_const_mul' _ (fun u => ENNReal.ofReal (F (u,w))) ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hTime] with u hu
    simp only [intervalZero,hu,dite_true]
    rw [reverseDrift,sub_neg_eq_add,sub_add_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp only [F,forcingExtension_of_mem hT w hu]
    exact ENNReal.ofReal_mul (sq_nonneg _)
  simp_rw [hEn]
  rw [lintegral_const_mul'' _ (mF.ennreal_ofReal.lintegral_prod_left'.aemeasurable),
    ← lintegral_prod_symm _ mF.ennreal_ofReal.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal hProd (ae_of_all _ hn),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  rw [integral_prod _ hProd]
  exact integral_congr_ae (hTime.mono (fun u hu => hRow u hu))

end DiffusionLower.CurrentManuscript
