import SqrtDiffusion.Channel.Score

/-!
# Actual score normalization

The physical observation law is the Gaussian convolution at noise variance
`exp (-2*u)`. Its density and log-density derivative are derived from the
already proved normalized channel. No Tweedie identity is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle

noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical standard deviation in global unit-noise normalization. -/
def noiseScale (u : ℝ) : ℝ := Real.exp (-u)

/-- Physical noise variance. -/
def noiseVariance (u : ℝ) : ℝ := Real.exp (-2 * u)

lemma noiseScale_pos (u : ℝ) : 0 < noiseScale u := Real.exp_pos _

lemma noiseScale_sq (u : ℝ) : noiseScale u ^ 2 = noiseVariance u := by
  rw [noiseScale, noiseVariance, ← Real.exp_nat_mul]
  congr 1
  ring

lemma noiseScale_eq_sqrt (u : ℝ) : noiseScale u = Real.sqrt (noiseVariance u) := by
  rw [← noiseScale_sq, Real.sqrt_sq (noiseScale_pos u).le]

lemma noiseScale_mul_exp (u : ℝ) : noiseScale u * Real.exp u = 1 := by
  rw [noiseScale, ← Real.exp_add]
  simp

/-- The approximate normalized posterior field computed from one score evaluation. -/
def normalizedField (score : ℝ → E → E) (u : ℝ) (z : E) : E :=
  z + noiseScale u • score (noiseVariance u) (noiseScale u • z)

lemma measurable_normalizedField {score : ℝ → E → E}
    (hscore : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (normalizedField score)) := by
  have hp : Measurable (fun p : ℝ × E => (noiseVariance p.1, noiseScale p.1 • p.2)) := by
    unfold noiseVariance noiseScale
    fun_prop
  have hs := hscore.comp hp
  have hn : Measurable (fun p : ℝ × E => noiseScale p.1) := by
    unfold noiseScale
    fun_prop
  exact measurable_snd.add (hn.smul hs)

/-- Physical Gaussian convolution, parametrized by the source's time `u`. -/
def physicalOutputLaw (μ : Measure E) (u : ℝ) : Measure E :=
  (Channel.outputLaw μ u).map (fun z => noiseScale u • z)

lemma physicalOutputLaw_eq_gaussian_convolution (μ : Measure E) (u : ℝ) :
    physicalOutputLaw μ u =
      (μ.prod (stdGaussian E)).map (fun p => p.1 + noiseScale u • p.2) := by
  rw [physicalOutputLaw, Channel.outputLaw, Channel.scaledOutput,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, smul_add, smul_smul, noiseScale_mul_exp, one_smul]

/-- Everywhere positive physical density; its Jacobian factor is retained. -/
def physicalOutputDensity (μ : Measure E) (u : ℝ) (x : E) : ℝ :=
  (noiseScale u)⁻¹ ^ Fintype.card ι *
    Channel.outputDensity μ u ((noiseScale u)⁻¹ • x)

/-- Scalar rescaling as a measurable equivalence. -/
def physicalScaleEquiv (u : ℝ) : E ≃ᵐ E where
  toFun z := noiseScale u • z
  invFun x := (noiseScale u)⁻¹ • x
  left_inv z := by simp [smul_smul, (noiseScale_pos u).ne']
  right_inv x := by simp [smul_smul, (noiseScale_pos u).ne']
  measurable_toFun := by
    change Measurable (fun z : E => noiseScale u • z)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : E => (noiseScale u)⁻¹ • x)
    fun_prop

lemma physicalOutputLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    physicalOutputLaw μ u =
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal (physicalOutputDensity μ u x)) := by
  rw [physicalOutputLaw, Channel.outputLaw_eq_withDensity]
  change ((volume : Measure E).withDensity _).map (physicalScaleEquiv u) = _
  have hf : Measurable (fun z : E => ENNReal.ofReal (Channel.outputDensity μ u z)) := by
    exact ((Channel.measurable_outputDensity μ).comp
      (show Measurable (fun z : E => (u, z)) from measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [Channel.map_withDensity_equiv _ _ _ hf]
  have hmap : (volume : Measure E).map (physicalScaleEquiv (ι := ι) u) =
      ENNReal.ofReal ((noiseScale u)⁻¹ ^ Fintype.card ι) • volume := by
    change (volume : Measure E).map (fun z => noiseScale u • z) = _
    rw [Measure.map_addHaar_smul volume (noiseScale_pos u).ne']
    congr 2
    rw [finrank_euclideanSpace, inv_pow, abs_of_pos]
    exact inv_pos.mpr (pow_pos (noiseScale_pos u) _)
  rw [hmap, withDensity_smul_measure, ← withDensity_smul]
  · congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, physicalOutputDensity, physicalScaleEquiv]
    rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (noiseScale_pos u).le) _)]
    rfl
  · exact ((Channel.measurable_outputDensity μ).comp
      (show Measurable (fun x : E => (u, (noiseScale u)⁻¹ • x)) from by fun_prop)).ennreal_ofReal

lemma physicalOutputDensity_pos (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (x : E) :
    0 < physicalOutputDensity μ u x := by
  exact mul_pos (pow_pos (inv_pos.mpr (noiseScale_pos u)) _) (Channel.outputDensity_pos μ u _)

/-- Actual physical score, identified with the log-density derivative below. -/
def physicalScore (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (x : E) : E :=
  (noiseScale u)⁻¹ •
    (Channel.posteriorMean μ u ((noiseScale u)⁻¹ • x) - (noiseScale u)⁻¹ • x)

lemma hasFDerivAt_log_physicalOutputDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (x : E) :
    HasFDerivAt (fun y => Real.log (physicalOutputDensity μ u y))
      (innerSL ℝ (physicalScore μ u x)) x := by
  have h := (Channel.hasFDerivAt_log_outputDensity μ hμ u ((noiseScale u)⁻¹ • x)).comp x
    ((hasFDerivAt_id x).const_smul (noiseScale u)⁻¹)
  have he : (fun y => Real.log (physicalOutputDensity μ u y)) =
      fun y => Real.log ((noiseScale u)⁻¹ ^ Fintype.card ι) +
        Real.log (Channel.outputDensity μ u ((noiseScale u)⁻¹ • y)) := by
    funext y
    exact Real.log_mul (pow_ne_zero _ (inv_ne_zero (noiseScale_pos u).ne')) (Channel.outputDensity_pos μ u _).ne'
  rw [he]
  have hd : innerSL ℝ (physicalScore μ u x) =
      (innerSL ℝ (Channel.posteriorMean μ u ((noiseScale u)⁻¹ • x) - (noiseScale u)⁻¹ • x)).comp
        ((noiseScale u)⁻¹ • ContinuousLinearMap.id ℝ E) := by
    ext v
    simp [physicalScore]
  rw [hd]
  exact h.const_add _

lemma physical_tweedie (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) :
    Channel.posteriorMean μ u z = z + noiseScale u • physicalScore μ u (noiseScale u • z) := by
  simp [physicalScore, smul_smul, (noiseScale_pos u).ne']

/-- Extended nonnegative error integrals cannot vanish by nonintegrability. -/
lemma normalized_score_error_lintegral (μ : Measure E) [IsProbabilityMeasure μ]
    (score : ℝ → E → E) (u : ℝ) :
    (∫⁻ z, ENNReal.ofReal (‖normalizedField score u z - Channel.posteriorMean μ u z‖ ^ 2)
      ∂Channel.outputLaw μ u) =
    ENNReal.ofReal (noiseVariance u) *
      ∫⁻ x, ENNReal.ofReal (‖score (noiseVariance u) x - physicalScore μ u x‖ ^ 2)
        ∂physicalOutputLaw μ u := by
  change _ = _ * ∫⁻ x, _ ∂(Channel.outputLaw μ u).map (physicalScaleEquiv u)
  rw [lintegral_map_equiv]
  have he : ∀ z : E,
      ENNReal.ofReal (‖normalizedField score u z - Channel.posteriorMean μ u z‖ ^ 2) =
        ENNReal.ofReal (noiseVariance u) *
          ENNReal.ofReal (‖score (noiseVariance u) (noiseScale u • z) -
            physicalScore μ u (noiseScale u • z)‖ ^ 2) := by
    intro z
    rw [physical_tweedie μ u z]
    simp only [normalizedField, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (noiseScale_pos u), mul_pow, noiseScale_sq]
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  simp_rw [he]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end
end SqrtDiffusion.Oracle
