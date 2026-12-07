import SqrtDiffusion.Channel.GaussianCell
import SqrtDiffusion.Channel.IntrinsicCopyMoment
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
lemma ofReal_exp_integral_le_lintegral_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hi : Integrable f μ) : ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) = ⊤
  · rw [htop]; exact le_top
  have he : Integrable (fun x => Real.exp (f x)) μ :=
    ⟨hf.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).mpr (lt_top_iff_ne_top.mpr htop)⟩
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) hi he
  rw [← ofReal_integral_eq_lintegral_ofReal he (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_le_ofReal hj
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorTheta (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z x : E) : ℝ :=
  ‖posteriorFluctuation μ u z x‖^2 + |inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x)|
noncomputable def posteriorCopyCost (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z x y : E) : ℝ :=
  ‖Real.exp u • y-Real.exp u • x‖^2+|posteriorCopyNoiseInner μ u z x y|
lemma integral_posteriorCopy_distance_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z y : E) : (∫ x, ‖Real.exp u • y-Real.exp u • x‖^2 ∂posterior μ u z) =
      ‖posteriorFluctuation μ u z y‖^2+operatorTrace (posteriorCovariance μ u z) := by
  have h := integral_dist_sq_decomposition (signalPosterior μ u z) (memLp_signalPosterior_nat μ u z 2)
    (Real.exp u • y)
  rw [integral_centered_norm_sq _ (memLp_signalPosterior_nat μ u z 2)] at h
  change (∫ x, ‖Real.exp u • y-x‖^2 ∂(posterior μ u z).map (fun x => Real.exp u • x)) = _ at h
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  exact h
lemma integrable_posteriorCopyCost (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z y : E) : Integrable (fun x => posteriorCopyCost μ u z x y) (posterior μ u z) := by
  have hs := ((memLp_const (Real.exp u • y)).sub ((memLp_posterior_nat μ u z 2).const_smul (Real.exp u))).integrable_norm_pow'
  exact hs.add (integrable_posteriorCopyNoiseInner μ u z y).abs
lemma posteriorTheta_le_integral_copyCost (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z y : E) : posteriorTheta μ u z y ≤ ∫ x, posteriorCopyCost μ u z x y ∂posterior μ u z := by
  have hi := integrable_posteriorCopyNoiseInner μ u z y
  have hs : Integrable (fun x => ‖Real.exp u • y-Real.exp u • x‖^2) (posterior μ u z) :=
    ((memLp_const (Real.exp u • y)).sub ((memLp_posterior_nat μ u z 2).const_smul (Real.exp u))).integrable_norm_pow'
  have hab := norm_integral_le_integral_norm (f := fun x => posteriorCopyNoiseInner μ u z x y) (μ := posterior μ u z)
  simp only [Real.norm_eq_abs] at hab
  rw [integral_posteriorCopyNoiseInner] at hab
  unfold posteriorTheta posteriorCopyCost
  rw [integral_add hs hi.abs, integral_posteriorCopy_distance_sq]
  have hc := trace_posteriorCovariance_nonneg μ u z
  have htri := abs_add_le (inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z y) +
    operatorTrace (posteriorCovariance μ u z)) (-operatorTrace (posteriorCovariance μ u z))
  rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hc] at htri
  linarith
lemma posteriorTheta_exp_le_copy_lintegral (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z y : E) : ENNReal.ofReal (Real.exp ((1/32:ℝ)*posteriorTheta μ u z y)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp ((1/32:ℝ)*posteriorCopyCost μ u z x y)) ∂posterior μ u z := by
  have hj := ofReal_exp_integral_le_lintegral_exp (posterior μ u z)
    (fun x => (1/32:ℝ)*posteriorCopyCost μ u z x y)
    (by unfold posteriorCopyCost posteriorCopyNoiseInner; fun_prop)
    ((integrable_posteriorCopyCost μ u z y).const_mul (1/32))
  rw [integral_const_mul] at hj
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hj
  exact mul_le_mul_of_nonneg_left (posteriorTheta_le_integral_copyCost μ u z y) (by norm_num)
lemma measurable_posteriorTheta (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : (ℝ × E) × E => posteriorTheta μ p.1.1 p.1.2 p.2) := by
  unfold posteriorTheta
  have hi : Measurable (fun p : (ℝ × E) × E => inner ℝ
      (p.1.2-posteriorMean μ p.1.1 p.1.2) (posteriorFluctuation μ p.1.1 p.1.2 p.2)) :=
    ((measurable_snd.comp measurable_fst).sub ((measurable_posteriorMean μ).comp measurable_fst)).inner (𝕜 := ℝ)
      (measurable_posteriorFluctuation μ)
  have ha : Measurable (fun p : (ℝ × E) × E => |inner ℝ
      (p.1.2-posteriorMean μ p.1.1 p.1.2) (posteriorFluctuation μ p.1.1 p.1.2 p.2)|) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  exact ((measurable_posteriorFluctuation μ).norm.pow_const 2).add ha
lemma measurable_posteriorTheta_fixed (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (fun p : E × E => posteriorTheta μ u p.1 p.2) := by
  convert (measurable_posteriorTheta μ).comp (show Measurable (fun p : E × E => ((u,p.1),p.2)) from by fun_prop) using 1
  rfl
lemma lintegral_joint_theta_le_copy (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫⁻ p : E × E, ENNReal.ofReal (Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2)) ∂jointLaw μ u) ≤
      ∫⁻ p : E × (E × E), ENNReal.ofReal (Real.exp ((1/32:ℝ)*posteriorCopyCost μ u p.1 p.2.1 p.2.2))
        ∂posteriorCopyLaw μ u := by
  have ht := ((measurable_posteriorTheta_fixed μ u).const_mul (1/32)).exp.ennreal_ofReal
  have hc : Measurable (fun p : E × (E × E) => ENNReal.ofReal
      (Real.exp ((1/32:ℝ)*posteriorCopyCost μ u p.1 p.2.1 p.2.2))) := by
    unfold posteriorCopyCost posteriorCopyNoiseInner; fun_prop
  rw [← posterior_disintegration, Measure.lintegral_compProd ht, posteriorCopyLaw,
    Measure.lintegral_compProd hc]
  apply lintegral_mono
  intro z
  dsimp only
  rw [posteriorCopyKernel_apply, lintegral_prod_symm _ (by
    unfold posteriorCopyCost posteriorCopyNoiseInner; fun_prop)]
  exact lintegral_mono (fun y => posteriorTheta_exp_le_copy_lintegral μ u z y)
lemma posteriorTheta_nonneg (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z x : E) :
    0 ≤ posteriorTheta μ u z x := by unfold posteriorTheta; positivity
lemma joint_theta_exp_integrable_and_bound (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun p : E × E => Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2)) (jointLaw μ u) ∧
      (∫ p : E × E, Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2) ∂jointLaw μ u) ≤
        posteriorCopyExponentialMoment μ u := by
  have hl := lintegral_joint_theta_le_copy μ u
  have hc : Integrable (fun p : E × (E × E) => Real.exp ((1/32:ℝ)*posteriorCopyCost μ u p.1 p.2.1 p.2.2))
      (posteriorCopyLaw μ u) := (posteriorCopy_ambient_exponential μ u).1
  rw [← ofReal_integral_eq_lintegral_ofReal hc (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))] at hl
  have hi : Integrable (fun p : E × E => Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2)) (jointLaw μ u) := by
    refine ⟨((measurable_posteriorTheta_fixed μ u).const_mul (1/32)).exp.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).mpr
      (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => (Real.exp_pos _).le))).mp hl
lemma joint_theta_exp_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) :
    (∫ p : E × E, Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2) ∂jointLaw μ u) ≤
      Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) :=
  (joint_theta_exp_integrable_and_bound μ u).2.trans
    (posteriorCopyExponentialMoment_le_intrinsic_of_time μ hδ hu)
end SqrtDiffusion.Channel
