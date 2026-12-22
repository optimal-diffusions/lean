import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientMoment
import DiffusionLower.Revision20261203.PreprocessingWrappedPosteriorCompare

/-! Exact centered Gaussian posterior and fixed-rate exponential moment
for the label bridge around its common, position-dependent center. -/
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3300000
variable {m : ℕ}

theorem wrapped_true_gaussian_noisy_posterior {v t : ℝ} (hv : 0<v) (ht : 0<t) (x : Euc m) :
    Dense.PhysicalChannel.posterior (physicalShiftGaussian v 0) t x =
      physicalShiftGaussian (wrappedBridgeVariance v t) (wrappedBridgeCenter v t x) := by
  let Q := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure Q := physicalShiftGaussian_probability hv _
  have hd : smoothedDensity Q t x=gaussianKernel m (v+t) x := by
    rw [←wrappedPosHeat_toReal_eq_smoothedDensity Q ht,wrappedPosHeat_gaussian _ _ hv ht,
      ENNReal.toReal_ofReal (gaussianKernel_pos (add_pos hv ht) _).le]
  rw [Dense.PhysicalChannel.posterior_eq_withDensity Q ht x,hd]
  let f := fun y : Euc m => ENNReal.ofReal (gaussianKernel m v (y-0))
  let g := fun y : Euc m => ENNReal.ofReal (gaussianKernel m t (x-y)/gaussianKernel m (v+t) x)
  have hf : Measurable f := by unfold f gaussianKernel; fun_prop
  have hg : Measurable g := by unfold g gaussianKernel; fun_prop
  change (volume.withDensity f).withDensity g=_
  rw [← withDensity_mul volume hf hg]
  unfold physicalShiftGaussian
  congr 1
  funext y
  change f y*g y=_
  unfold f g
  rw [sub_zero,← ENNReal.ofReal_mul (gaussianKernel_pos hv _).le]
  congr 1
  rw [← mul_div_assoc,wrapped_gaussian_kernel_product hv ht]
  exact mul_div_cancel_left₀ _ (gaussianKernel_pos (add_pos hv ht) x).ne'

theorem wrapped_gaussian_centered_exponential {t : ℝ} (ht : 0<t) (c : Euc m) :
    (∫⁻ y, ENNReal.ofReal (exp (‖y-c‖^2/(4*t))) ∂physicalShiftGaussian t c)=
      ENNReal.ofReal ((2:ℝ)^((m:ℝ)/2)) := by
  let f := fun y : Euc m => ENNReal.ofReal (exp (‖y-c‖^2/(4*t)))
  have hF : Measurable f := by unfold f; fun_prop
  have hD : Measurable fun y : Euc m => ENNReal.ofReal (gaussianKernel m t (y-c)) := by
    unfold gaussianKernel
    fun_prop
  change ∫⁻ y, f y ∂volume.withDensity (fun y => ENNReal.ofReal (gaussianKernel m t (y-c)))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  have h (y : Euc m) : ENNReal.ofReal (gaussianKernel m t (y-c))*f y=
      ENNReal.ofReal ((2:ℝ)^((m:ℝ)/2))*ENNReal.ofReal (gaussianKernel m (2*t) (y-c)) := by
    unfold f
    rw [mul_comm,← ENNReal.ofReal_mul (exp_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^((m:ℝ)/2))]
    exact congrArg ENNReal.ofReal (wrapped_gaussian_square_tilt_factor ht (y-c))
  change (∫⁻ y, ENNReal.ofReal (gaussianKernel m t (y-c))*f y ∂volume)=_
  simp_rw [h]
  have hD' : Measurable fun y : Euc m => ENNReal.ofReal (gaussianKernel m (2*t) (y-c)) := by
    unfold gaussianKernel
    fun_prop
  rw [lintegral_const_mul _ hD']
  have H := (physicalShiftGaussian_probability (by positivity : 0<2*t) c).measure_univ
  unfold physicalShiftGaussian at H
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
  rw [H,mul_one]

theorem wrapped_gaussian_shifted_uniform_exponential {s B : ℝ} (hs : 0<s) (hs1 : s≤1)
    (p c : Euc m) (hB : ‖c-p‖^2≤B) :
    (∫⁻ y, ENNReal.ofReal (exp ((1/8)*‖y-p‖^2)) ∂physicalShiftGaussian s c)≤
      ENNReal.ofReal (exp (B/4+((m:ℝ)/2)*log 2)) := by
  let g := fun y : Euc m => ENNReal.ofReal (exp (‖y-c‖^2/(4*s)))
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (exp (B/4))*g y ∂physicalShiftGaussian s c := by
      apply lintegral_mono
      intro y
      have H := norm_add_le (y-c) (c-p)
      rw [sub_add_sub_cancel] at H
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 H
      have h' : (1/8:ℝ)*‖y-p‖^2 ≤ B/4+‖y-c‖^2/4 := by
        nlinarith only [h,hB,sq_nonneg (‖y-c‖-‖c-p‖)]
      have h'' : ‖y-c‖^2/4 ≤ ‖y-c‖^2/(4*s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      change ENNReal.ofReal (exp ((1/8)*‖y-p‖^2))≤
        ENNReal.ofReal (exp (B/4))*ENNReal.ofReal (exp (‖y-c‖^2/(4*s)))
      rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (h'.trans (add_le_add_right h'' _)))
    _ = _ := by
      rw [lintegral_const_mul _ hg,wrapped_gaussian_centered_exponential hs,
        ← ENNReal.ofReal_mul (exp_nonneg _),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← exp_add]
      rw [mul_comm (log 2)]

theorem wrapped_label_bridge_exponential_about_common {r : ℕ} (c z : Euc r)
    {R t : ℝ} (ht : 0<t) (hR : ‖c‖^2≤R) :
    (∫⁻ y, ENNReal.ofReal (exp ((1/8)*‖y-(1/(1+t)) • z‖^2)) ∂wrappedLabelBridgeLaw c z t)≤
      ENNReal.ofReal (exp (R/4+((r:ℝ)/2)*log 2)) := by
  unfold wrappedLabelBridgeLaw
  apply wrapped_gaussian_shifted_uniform_exponential (by positivity) (by
    apply (div_le_iff₀ (show 0<1+t by positivity)).2; linarith)
  have h : wrappedLabelBridgeMean c z t-(1/(1+t)) • z=(t/(1+t)) • c := by
    unfold wrappedLabelBridgeMean
    rw [smul_sub,show c+((1/(1+t)) • z - (1/(1+t)) • c)-(1/(1+t)) • z =
        c-(1/(1+t)) • c by abel]
    have h0 : 1-1/(1+t)=t/(1+t) := by
      field_simp [show 1+t≠0 by positivity]
      ring
    rw [← h0,sub_smul,one_smul]
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans hR
  have hU : t/(1+t)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  nlinarith only [hU,mul_nonneg (show 0≤t/(1+t) by positivity) (sub_nonneg.2 hU)]

end
end DiffusionLower.Revision20261203
