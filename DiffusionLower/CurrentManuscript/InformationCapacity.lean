import DiffusionLower.CurrentManuscript.InformationGaussianMoments
import DiffusionLower.CurrentManuscript.InformationIncrement

/-! Finite prior second moment gives vanishing genuine information at negative-infinite time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped InnerProductSpace Topology
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 700000

theorem channel_information_capacity_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (channelMutualInformation μ u).toReal≤(exp u)^2*(∫x,‖x‖^2 ∂μ) := by
  let P := outputLaw μ u
  let m := ∫x : E,x ∂μ
  let M := ∫x : E,‖x‖^2 ∂μ
  have hOut := SqrtDiffusion.Diffusion.memLp_channelOutput_two μ hμ u
  have hOi : Integrable (id : E → E) P := hOut.integrable (by norm_num)
  have hO2 : Integrable (fun z : E => ‖z‖^2) P := hOut.integrable_norm_pow'
  have hInnerI : Integrable (fun z : E => ⟪exp u • m,z⟫_ℝ) P := hOi.const_inner _
  let poly : E → ℝ := fun z => (‖z‖^2-2*⟪exp u • m,z⟫_ℝ+(exp u)^2*M)/2
  have hPolyI : Integrable poly P :=
    ((hO2.sub (hInnerI.const_mul 2)).add (integrable_const _)).div_const 2
  have hPoint (z : E) : -log (normalizer μ u z)≤poly z := by
    have hh := (information_normalizer_log_bounds μ hμ u z).2
    rw [information_prior_residual_second_moment μ hμ u z,← real_inner_comm z (exp u • (∫x : E,x ∂μ))] at hh
    exact hh
  have hBound := integral_mono (integrable_information_log_normalizer μ hμ u).neg hPolyI hPoint
  have hInner : (∫z : E,⟪exp u • m,z⟫_ℝ ∂P)=‖exp u • m‖^2 := by
    change (∫z : E,⟪exp u • m,id z⟫_ℝ ∂P)=_
    rw [integral_inner hOi]
    change ⟪exp u • m,∫z : E,z ∂outputLaw μ u⟫_ℝ=_
    rw [information_output_first_moment μ hμ u]
    exact real_inner_self_eq_norm_sq _
  change (∫z : E,-log (normalizer μ u z) ∂P)≤∫z,poly z ∂P at hBound
  change (∫z : E,-log (normalizer μ u z) ∂P)≤
    ∫z : E,(‖z‖^2-2*⟪exp u • m,z⟫_ℝ+(exp u)^2*M)/2 ∂P at hBound
  rw [integral_div,integral_add (f:=fun z : E => ‖z‖^2-2*⟪exp u • m,z⟫_ℝ)
      (g:=fun _ : E => (exp u)^2*M) (hO2.sub (hInnerI.const_mul 2)) (integrable_const _),
    integral_sub (f:=fun z : E => ‖z‖^2) (g:=fun z : E => 2*⟪exp u • m,z⟫_ℝ)
      hO2 (hInnerI.const_mul 2),integral_const_mul,hInner] at hBound
  simp only [integral_const,probReal_univ,one_smul] at hBound
  change (∫z : E,-log (normalizer μ u z) ∂outputLaw μ u)≤
    ((∫z : E,‖z‖^2 ∂outputLaw μ u)-2*‖exp u • m‖^2+(exp u)^2*M)/2 at hBound
  rw [information_output_second_moment μ hμ u,integral_neg] at hBound
  rw [channel_mutual_information_formula μ hμ u]
  nlinarith only [hBound,sq_nonneg ‖exp u • m‖]

theorem tendsto_channel_information_atBot (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    Tendsto (fun u => (channelMutualInformation μ u).toReal) atBot (𝓝 0) := by
  have hT : Tendsto (fun u : ℝ => (exp u)^2*(∫x,‖x‖^2 ∂μ)) atBot (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] using
      (tendsto_exp_atBot.pow 2).mul_const (∫x : E,‖x‖^2 ∂μ)
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (channel_information_capacity_bound μ hμ) hT

end DiffusionLower.CurrentManuscript
