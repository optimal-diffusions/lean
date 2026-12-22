import DiffusionLower.CurrentManuscript.InformationKL

/-! Exact first and second moments of the actual Gaussian-channel output. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 600000

theorem information_output_first_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (∫z,z ∂outputLaw μ u)=exp u • (∫x,x ∂μ) := by
  have hX : Integrable (fun p : E × E => exp u • p.1) (μ.prod (stdGaussian E)) :=
    ((hμ.integrable (by norm_num)).smul (exp u)).comp_fst _
  have hG : Integrable (fun p : E × E => p.2) (μ.prod (stdGaussian E)) :=
    IsGaussian.integrable_id.comp_snd μ
  rw [outputLaw,scaledOutput,integral_map (by fun_prop) (by fun_prop),integral_add hX hG,
    integral_fun_fst (μ:=μ) (ν:=stdGaussian E) (fun x : E => exp u • x),
    integral_fun_snd (μ:=μ) (ν:=stdGaussian E) (fun x : E => x),integral_smul]
  simp only [probReal_univ,one_smul,integral_id_stdGaussian,add_zero]

theorem information_output_second_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (∫z,‖z‖^2 ∂outputLaw μ u)=(exp u)^2*(∫x,‖x‖^2 ∂μ)+(Fintype.card ι:ℝ) := by
  have hXm := (hμ.comp_fst (stdGaussian E)).const_smul (exp u)
  have hGm := (IsGaussian.memLp_two_id (μ:=stdGaussian E)).comp_snd μ
  have hX : Integrable (fun p : E × E => ‖exp u • p.1‖^2) (μ.prod (stdGaussian E)) := hXm.integrable_norm_pow'
  have hG : Integrable (fun p : E × E => ‖p.2‖^2) (μ.prod (stdGaussian E)) := hGm.integrable_norm_pow'
  have hC : Integrable (fun p : E × E => ⟪exp u • p.1,p.2⟫_ℝ) (μ.prod (stdGaussian E)) := by
    apply (hXm.norm.integrable_mul hGm.norm).mono' (by fun_prop)
    filter_upwards with p
    exact norm_inner_le_norm (𝕜:=ℝ) _ _
  have hCzero : (∫p : E × E,⟪exp u • p.1,p.2⟫_ℝ ∂μ.prod (stdGaussian E))=0 := by
    rw [integral_prod _ hC]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change (∫y : E,⟪exp u • x,id y⟫_ℝ ∂stdGaussian E)=(0:ℝ)
    rw [integral_inner (IsGaussian.integrable_id (μ:=stdGaussian E))]
    simp only [id_eq,integral_id_stdGaussian,inner_zero_right]
  rw [outputLaw,scaledOutput,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_add_sq_real]
  rw [integral_add (f:=fun p : E × E => ‖exp u • p.1‖^2+2*⟪exp u • p.1,p.2⟫_ℝ)
    (g:=fun p : E × E => ‖p.2‖^2) (hX.add (hC.const_mul 2)) hG,
    integral_add (f:=fun p : E × E => ‖exp u • p.1‖^2)
      (g:=fun p : E × E => 2*⟪exp u • p.1,p.2⟫_ℝ) hX (hC.const_mul 2),integral_const_mul,hCzero]
  have hNorm : (fun p : E × E => ‖exp u • p.1‖^2)=fun p => (exp u)^2*‖p.1‖^2 := by
    funext p
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow]
  rw [hNorm,integral_const_mul,integral_fun_fst (μ:=μ) (ν:=stdGaussian E) (fun x : E => ‖x‖^2),
    integral_fun_snd (μ:=μ) (ν:=stdGaussian E) (fun x : E => ‖x‖^2)]
  simp only [probReal_univ,one_smul,integral_norm_sq_stdGaussian,mul_zero,add_zero]

theorem information_prior_residual_second_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    (∫x,‖z-exp u • x‖^2 ∂μ)=‖z‖^2-2*⟪z,exp u • (∫x,x ∂μ)⟫_ℝ+
      (exp u)^2*(∫x,‖x‖^2 ∂μ) := by
  have hY : MemLp (fun x : E => exp u • x) 2 μ := hμ.const_smul (exp u)
  have hYi := hY.integrable (by norm_num)
  have hX : Integrable (fun x : E => ‖x‖^2) μ := hμ.integrable_norm_pow'
  simp_rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow]
  rw [integral_add (f:=fun x : E => ‖z‖^2-2*⟪z,exp u • x⟫_ℝ)
      (g:=fun x : E => (exp u)^2*‖x‖^2)
      ((integrable_const _).sub ((hYi.const_inner z).const_mul 2)) (hX.const_mul _),
    integral_sub (f:=fun _ : E => ‖z‖^2) (g:=fun x : E => 2*⟪z,exp u • x⟫_ℝ)
      (integrable_const _) ((hYi.const_inner z).const_mul 2),integral_const_mul,integral_const_mul,
    integral_inner hYi,integral_smul]
  simp only [integral_const,probReal_univ,one_smul]

end DiffusionLower.CurrentManuscript
