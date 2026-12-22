import DiffusionLower.Model.RevisedScoreDerivative
import SqrtDiffusion.Channel.Averaging
import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientMoment

/-! A true posterior energy inequality at an arbitrary fixed center
implies both a score-covariance bound and true mean closeness there. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Revision20261203
noncomputable section
open SqrtDiffusion.Channel
set_option maxHeartbeats 2400000
variable {d : ℕ}

theorem wrapped_centered_channel_posterior_identity (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (u : ℝ) (z p : Euc d) :
    (∫ x, ‖p-exp u • x‖^2 ∂posterior μ u z)=
      operatorTrace (posteriorCovariance μ u z)+‖p-posteriorMean μ u z‖^2 := by
  have hY := (memLp_posterior_nat μ u z 2).const_smul (exp u)
  change MemLp (fun x : Euc d => exp u • x) 2 (posterior μ u z) at hY
  have hi := hY.integrable (by norm_num)
  have hsq := hY.integrable_norm_pow'
  have hc : Integrable (fun x : Euc d => 2*inner ℝ p (exp u • x)) (posterior μ u z) :=
    (hi.const_inner p).const_mul 2
  have htrace := trace_centered_covariance (signalPosterior μ u z) (memLp_signalPosterior_nat μ u z 2)
  change operatorTrace (posteriorCovariance μ u z)=_ at htrace
  rw [signalPosterior,integral_map (by fun_prop) (by fun_prop)] at htrace
  change operatorTrace (posteriorCovariance μ u z)=
    (∫ x, ‖exp u • x‖^2 ∂posterior μ u z)-‖posteriorMean μ u z‖^2 at htrace
  simp_rw [norm_sub_sq_real]
  have hd : Integrable (fun x : Euc d => ‖p‖^2-2*inner ℝ p (exp u • x)) (posterior μ u z) :=
    (integrable_const _).sub hc
  rw [integral_add hd hsq,integral_sub (integrable_const _) hc,integral_const_mul,integral_inner hi,
    ← posteriorMean_eq_integral,integral_const,probReal_univ,one_smul,htrace]
  ring

theorem wrapped_physical_moment_controls_covariance_mean (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    {t E : ℝ} (ht : 0<t) (hE : 0≤E) (x p : Euc d)
    (h : (∫ y,‖y-p‖^2 ∂Dense.PhysicalChannel.posterior μ t x)≤E) :
    ‖physicalCovariance μ t x‖≤E/t ∧
      ‖Dense.PhysicalChannel.posteriorMean μ t x-p‖≤sqrt E := by
  let a := (sqrt t)⁻¹
  let u := log a
  let z := a • x
  have ha : 0<a := inv_pos.2 (sqrt_pos.2 ht)
  have he : exp u=a := exp_log ha
  have hPost : posterior μ u z=Dense.PhysicalChannel.posterior μ t x :=
    channelPosterior_eq_physical μ ht x
  have hMean : posteriorMean μ u z=a • Dense.PhysicalChannel.posteriorMean μ t x := by
    rw [posteriorMean_eq_smul_integral,he,hPost]
    rfl
  have H := wrapped_centered_channel_posterior_identity μ u z (a • p)
  rw [he,hPost,hMean] at H
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow,integral_const_mul] at H
  have hT := trace_posteriorCovariance_nonneg μ u z
  have H' := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  simp_rw [norm_sub_rev p] at H
  have hScale : a^2=t⁻¹ := by unfold a; rw [inv_pow,sq_sqrt ht.le]
  constructor
  · have hN := norm_posteriorCovariance_le_trace μ u z
    change ‖posteriorCovariance μ u z‖≤_
    apply hN.trans
    calc
      _ ≤ a^2*E := by
        have h0 := mul_nonneg (sq_nonneg a) (sq_nonneg ‖Dense.PhysicalChannel.posteriorMean μ t x-p‖)
        linarith only [H,H',h0]
      _ = E/t := by rw [hScale,div_eq_mul_inv,mul_comm]
  · apply (le_sqrt (norm_nonneg _) hE).2
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [H,H',hT]

theorem wrapped_physical_score_fderiv_from_energy (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t E : ℝ} (ht : 0<t) (hE : 0≤E) (x p : Euc d)
    (h : (∫ y,‖y-p‖^2 ∂Dense.PhysicalChannel.posterior μ t x)≤E) :
    ‖fderiv ℝ (exactScore μ t) x‖≤t⁻¹+E/t^2 := by
  rw [(hasFDerivAt_exactPhysicalScore μ hμ ht x).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
  calc
    _ ≤ t⁻¹*(‖physicalCovariance μ t x‖+‖ContinuousLinearMap.id ℝ (Euc d)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 ht.le)
    _ ≤ t⁻¹*(E/t+1) := mul_le_mul_of_nonneg_left
      (add_le_add (wrapped_physical_moment_controls_covariance_mean μ ht hE x p h).1
        ContinuousLinearMap.norm_id_le) (inv_nonneg.2 ht.le)
    _ = _ := by ring

end
end DiffusionLower.Revision20261203
