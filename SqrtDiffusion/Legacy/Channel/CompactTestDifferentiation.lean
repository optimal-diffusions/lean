import SqrtDiffusion.Channel.CompactTestPosterior

/-! # Differentiate the genuine fixed-noise channel expectation

All parameter-integral hypotheses are proved on the actual prior/Gaussian product.
The local bound uses the prior first moment derived from L², with no global time
bound and no density assumption on the prior.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

 theorem norm_compactTest_signal_local_le (f : E → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ C) (u : ℝ) {v : ℝ} (hv : v ∈ Metric.ball u 1)
    (x g : E) :
    ‖fderiv ℝ f (Real.exp v • x+g) (Real.exp v • x)‖ ≤ C*Real.exp (u+1)*‖x‖ := by
  have he : ‖Real.exp v • x‖ ≤ Real.exp (u+1)*‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hv' : |v-u| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hv
    have := le_abs_self (v-u)
    linarith
  calc
    _ ≤ ‖fderiv ℝ f (Real.exp v • x+g)‖*‖Real.exp v • x‖ :=
      (fderiv ℝ f _).le_opNorm _
    _ ≤ C*(Real.exp (u+1)*‖x‖) := mul_le_mul (hb _) he (norm_nonneg _) hC
    _ = _ := by ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {f : EuclideanSpace ℝ ι → ℝ}

omit [IsProbabilityMeasure prior] in
 theorem integral_compactTest_output_eq_product (hf : ContDiff ℝ 2 f) (u : ℝ) :
    (∫ z, f z ∂outputLaw prior u) =
      ∫ p : E × E, f (Real.exp u • p.1+p.2) ∂prior.prod (stdGaussian E) := by
  change (∫ z, f z ∂(prior.prod (stdGaussian E)).map (fun p => Real.exp u • p.1+p.2)) = _
  exact integral_map (by fun_prop) hf.continuous.measurable.aestronglyMeasurable

 theorem hasDerivAt_integral_compactTest_latent (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (u : ℝ) :
    HasDerivAt (fun v => ∫ p : E × E, f (Real.exp v • p.1+p.2) ∂prior.prod (stdGaussian E))
      (∫ p : E × E, fderiv ℝ f (Real.exp u • p.1+p.2) (Real.exp u • p.1)
        ∂prior.prod (stdGaussian E)) u := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  have hfc := hf.continuous
  have hdc := continuous_compactTest_fderiv hf
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v (p : E × E) => f (Real.exp v • p.1+p.2))
    (F' := fun v (p : E × E) => fderiv ℝ f (Real.exp v • p.1+p.2) (Real.exp v • p.1))
    (s := Metric.ball u 1) (bound := fun p : E × E => C₁*Real.exp (u+1)*‖p.1‖)
    (Metric.ball_mem_nhds u (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun v => (by fun_prop :
      Continuous (fun p : E × E => f (Real.exp v • p.1+p.2))).measurable.aestronglyMeasurable
  · exact integrable_compactTest_comp hf hc (by fun_prop)
  · exact (by fun_prop : Continuous (fun p : E × E =>
      fderiv ℝ f (Real.exp u • p.1+p.2) (Real.exp u • p.1))).measurable.aestronglyMeasurable
  · filter_upwards [] with p v hv
    exact norm_compactTest_signal_local_le f h₁ b₁ u hv p.1 p.2
  · exact (((hμ.integrable (by norm_num)).norm).comp_fst (stdGaussian E)).const_mul _
  · filter_upwards [] with p v _
    exact (compactTest_hasFDerivAt hf _).comp_hasDerivAt v
      (((Real.hasDerivAt_exp v).smul_const p.1).add_const p.2)

 theorem continuous_integral_compactTest_signal_product (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) :
    Continuous (fun u => ∫ p : E × E,
      fderiv ℝ f (Real.exp u • p.1+p.2) (Real.exp u • p.1) ∂prior.prod (stdGaussian E)) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  have hdc := continuous_compactTest_fderiv hf
  apply continuous_iff_continuousAt.mpr
  intro u
  apply continuousAt_of_dominated (bound := fun p : E × E => C₁*Real.exp (u+1)*‖p.1‖)
  · exact Filter.Eventually.of_forall fun v => (by fun_prop : Continuous (fun p : E × E =>
      fderiv ℝ f (Real.exp v • p.1+p.2) (Real.exp v • p.1))).measurable.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds u (by norm_num : (0:ℝ)<1)] with v hv
    exact Filter.Eventually.of_forall fun p => norm_compactTest_signal_local_le f h₁ b₁ u hv p.1 p.2
  · exact (((hμ.integrable (by norm_num)).norm).comp_fst (stdGaussian E)).const_mul _
  · exact Filter.Eventually.of_forall fun p => (by fun_prop : Continuous (fun v =>
      fderiv ℝ f (Real.exp v • p.1+p.2) (Real.exp v • p.1))).continuousAt

 theorem hasDerivAt_channel_compactTest (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (u : ℝ) :
    HasDerivAt (fun v => ∫ z, f z ∂outputLaw prior v)
      (∫ z, fderiv ℝ f z (posteriorMean prior u z) ∂outputLaw prior u) u := by
  simpa only [integral_compactTest_output_eq_product prior hf,
    integral_compactTest_mean_eq_signal_product prior hf hc hμ] using
      hasDerivAt_integral_compactTest_latent prior hf hc hμ u

 theorem continuous_channel_compactTest_mean (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) :
    Continuous (fun u => ∫ z, fderiv ℝ f z (posteriorMean prior u z) ∂outputLaw prior u) := by
  simpa only [integral_compactTest_mean_eq_signal_product prior hf hc hμ] using
    continuous_integral_compactTest_signal_product prior hf hc hμ

end SqrtDiffusion.Channel
