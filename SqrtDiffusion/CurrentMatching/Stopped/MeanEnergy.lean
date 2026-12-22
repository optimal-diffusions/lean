import SqrtDiffusion.Diffusion.ResamplingMoments
import SqrtDiffusion.Diffusion.ChannelOutputSecondMoment

/-! Sharp second-moment contraction for the genuine normalized posterior mean. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem posteriorMean_norm_sq_le_posterior_signal (u : ℝ) (z : E) :
    ‖posteriorMean prior u z‖^2≤∫ x,‖Real.exp u • x‖^2 ∂posterior prior u z := by
  have hY:=(memLp_posterior_nat prior u z 2).const_smul (Real.exp u)
  change MemLp (fun x : E => Real.exp u • x) 2 (posterior prior u z) at hY
  simpa only [← posteriorMean_eq_integral] using
    norm_integral_pow_le (posterior prior u z) 2
      (hY.integrable (by norm_num)) hY.integrable_norm_pow'

theorem integrable_posterior_signal_energy (hp : MemLp id 2 prior) (u : ℝ) :
    Integrable (fun z => ∫ x,‖Real.exp u • x‖^2 ∂posterior prior u z) (outputLaw prior u) := by
  have hi:=(memLp_joint_signal prior u hp).integrable_norm_pow'
  rw [← posterior_disintegration] at hi
  exact hi.integral_compProd

theorem memLp_posteriorMean_output (hp : MemLp id 2 prior) (u : ℝ) :
    MemLp (posteriorMean prior u) 2 (outputLaw prior u) := by
  have hm : Measurable (posteriorMean prior u):=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_posterior_signal_energy prior hp u).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using posteriorMean_norm_sq_le_posterior_signal prior u z

theorem integral_posteriorMean_norm_sq_le (hp : MemLp id 2 prior) (u : ℝ) :
    (∫ z,‖posteriorMean prior u z‖^2 ∂outputLaw prior u)≤
      Real.exp (2*u)*(∫ x,‖x‖^2 ∂prior) := by
  calc
    _ ≤ ∫ z,∫ x,‖Real.exp u • x‖^2 ∂posterior prior u z ∂outputLaw prior u :=
      integral_mono (memLp_posteriorMean_output prior hp u).integrable_norm_pow'
        (integrable_posterior_signal_energy prior hp u)
        (posteriorMean_norm_sq_le_posterior_signal prior u)
    _ = ∫ p : E × E,‖Real.exp u • p.1‖^2 ∂prior.prod (stdGaussian E) :=
      integral_posterior prior u (f:=fun p : E × E => ‖Real.exp u • p.2‖^2)
        (by fun_prop) (memLp_joint_signal prior u hp).integrable_norm_pow'
    _ = _ := by
      simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos u),mul_pow]
      rw [integral_const_mul,integral_fun_fst (μ:=prior) (ν:=stdGaussian E) (fun x : E => ‖x‖^2)]
      simp only [probReal_univ,one_smul]
      rw [← Real.exp_nat_mul]
      norm_num


theorem integral_output_norm_sq (hp : MemLp id 2 prior) (u : ℝ) :
    (∫ z,‖z‖^2 ∂outputLaw prior u)=
      Real.exp (2*u)*(∫ x,‖x‖^2 ∂prior)+(Fintype.card ι:ℝ) := by
  let γ:=stdGaussian E
  have hX:=((hp.comp_fst γ).const_smul (Real.exp u))
  have hG:=(IsGaussian.memLp_two_id (μ:=γ)).comp_snd prior
  change MemLp (fun p : E × E => Real.exp u • p.1) 2 (prior.prod γ) at hX
  change MemLp (fun p : E × E => p.2) 2 (prior.prod γ) at hG
  have hProd : MemLp (fun p : E × E => ‖Real.exp u • p.1‖*‖p.2‖) 1 (prior.prod γ):=hX.norm.mul hG.norm
  have hCross : Integrable (fun p : E × E => inner ℝ (Real.exp u • p.1) p.2) (prior.prod γ):=
    (hProd.integrable le_rfl).mono' (by fun_prop) (Filter.Eventually.of_forall (fun p => norm_inner_le_norm (𝕜:=ℝ) _ _))
  have hZero : (∫ p : E × E,inner ℝ (Real.exp u • p.1) p.2 ∂prior.prod γ)=0 := by
    rw [integral_prod _ hCross]
    have hgi : Integrable (id : E → E) γ:=(IsGaussian.memLp_two_id (μ:=γ)).integrable (by norm_num)
    have he : ∀ x : E,(∫ g : E,inner ℝ (Real.exp u • x) g ∂γ)=0 := by
      intro x
      change (∫ g : E,inner ℝ (Real.exp u • x) (id g) ∂γ)=0
      rw [integral_inner hgi]
      simp [γ,integral_id_stdGaussian]
    simp only [he,integral_zero]
  rw [outputLaw,scaledOutput,integral_map (by fun_prop) (by fun_prop)]
  change (∫ p : E × E,‖Real.exp u • p.1+p.2‖^2 ∂prior.prod γ)=_
  simp_rw [norm_add_sq_real]
  rw [integral_add (f:=fun p : E × E => ‖Real.exp u • p.1‖^2+2*inner ℝ (Real.exp u • p.1) p.2)
    (hX.integrable_norm_pow'.add (hCross.const_mul 2)) hG.integrable_norm_pow',
    integral_add (f:=fun p : E × E => ‖Real.exp u • p.1‖^2) hX.integrable_norm_pow' (hCross.const_mul 2),
    integral_const_mul,hZero,mul_zero,add_zero]
  have he : (fun p : E × E => ‖Real.exp u • p.1‖^2)=
      fun p => (Real.exp u)^2*‖p.1‖^2 := by
    funext p
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos u),mul_pow]
  have hxe : (∫ p : E × E,‖Real.exp u • p.1‖^2 ∂prior.prod γ)=
      Real.exp (2*u)*(∫ x,‖x‖^2 ∂prior) := by
    rw [he,integral_const_mul]
    have H:=integral_fun_fst (μ:=prior) (ν:=γ) (fun x : E => ‖x‖^2)
    rw [H]
    simp only [probReal_univ,one_smul]
    rw [← Real.exp_nat_mul]
    norm_num
  have hge : (∫ p : E × E,‖p.2‖^2 ∂prior.prod γ)=(Fintype.card ι:ℝ) := by
    have H:=integral_fun_snd (μ:=prior) (ν:=γ) (fun x : E => ‖x‖^2)
    simpa only [probReal_univ,one_smul,γ,integral_norm_sq_stdGaussian] using H
  rw [hxe,hge]

end SqrtDiffusion.CurrentMatching.Stopped
