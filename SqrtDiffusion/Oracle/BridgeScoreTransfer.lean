import SqrtDiffusion.Oracle.LocalizationBridge

/-! # Dimension-free squared score projection on the actual bridge law

The nonnegative identity is proved before using L² to obtain integrability.
The input field is evaluated at the later observation, so it can be irregular.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- Exact nonnegative Gaussian projection second moment, with no dimension factor. -/
lemma lintegral_gaussian_projection_sq (x : E) :
    ∫⁻ g, ENNReal.ofReal (⟪g, x⟫ ^ 2) ∂γ = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hm : MemLp (fun g : E => ⟪x, g⟫) 2 γ :=
    (IsGaussian.memLp_two_id (μ := γ)).const_inner x
  have hi : Integrable (fun g : E => ⟪g, x⟫ ^ 2) γ := by
    simpa only [real_inner_comm] using hm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  simpa only [real_inner_comm, pow_two, real_inner_self_eq_norm_sq] using
    Posterior.integral_inner_mul_inner_stdGaussian x x

private lemma measurable_product_projection (e : E → E) (he : Measurable e) :
    Measurable (fun p : E × E => ⟪p.2, e p.1⟫) :=
  continuous_inner.measurable.comp (measurable_snd.prodMk (he.comp measurable_fst))

/-- The arbitrary field can depend on the observation; the bridge remains an independent factor. -/
theorem lintegral_product_bridge_projection_sq (μ : Measure E) [SFinite μ]
    (e : E → E) (he : Measurable e) :
    ∫⁻ p : E × E, ENNReal.ofReal (⟪p.2, e p.1⟫ ^ 2) ∂μ.prod γ =
      ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂μ := by
  rw [lintegral_prod]
  · simp only [lintegral_gaussian_projection_sq]
  · exact (Measurable.ennreal_ofReal ((measurable_product_projection e he).pow_const 2)).aemeasurable

/-- L² of the actual field supplies genuine projection-square integrability. -/
theorem integrable_product_bridge_projection_sq (μ : Measure E) [SFinite μ]
    (e : E → E) (he : Measurable e) (hL2 : MemLp e 2 μ) :
    Integrable (fun p : E × E => ⟪p.2, e p.1⟫ ^ 2) (μ.prod γ) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_product_projection e he).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mp
  rw [lintegral_product_bridge_projection_sq μ e he]
  exact (lintegral_ofReal_ne_top_iff_integrable (he.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2)

/-- Exact real squared-error projection identity, with actual L² integrability. -/
theorem integral_product_bridge_projection_sq (μ : Measure E) [SFinite μ]
    (e : E → E) (he : Measurable e) (hL2 : MemLp e 2 μ) :
    ∫ p : E × E, ⟪p.2, e p.1⟫ ^ 2 ∂μ.prod γ = ∫ z, ‖e z‖ ^ 2 ∂μ := by
  have hi := integrable_product_bridge_projection_sq μ e he hL2
  have hi₂ := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi₂.1,
    lintegral_product_bridge_projection_sq μ e he]

/-- Actual scalar score projection on the localization pair. -/
def localizationBridgeProjection (a : ℝ) (e : E → E) (p : E × E) : ℝ :=
  ⟪(Real.sqrt a)⁻¹ • (queryScale a • p.1 - p.2), e p.2⟫

lemma measurable_localizationBridgeProjection (a : ℝ) (e : E → E) (he : Measurable e) :
    Measurable (localizationBridgeProjection a e) := by
  unfold localizationBridgeProjection
  have hv : Measurable (fun p : E × E =>
      (Real.sqrt a)⁻¹ • (queryScale a • p.1 - p.2)) := by fun_prop
  exact continuous_inner.measurable.comp (hv.prodMk (he.comp measurable_snd))

/-- The exact nonnegative identity on the actual localization coupling. -/
theorem lintegral_localizationBridgeProjection_sq (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (e : E → E) (he : Measurable e) :
    ∫⁻ p, ENNReal.ofReal (localizationBridgeProjection a e p ^ 2)
        ∂localizationCoupling prior u a =
      ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2)
        ∂Channel.outputLaw prior (u + Real.log (queryScale a)) := by
  rw [← lintegral_product_bridge_projection_sq _ e he, ← localizationCoupling_bridge_product prior u a ha,
    lintegral_map (Measurable.ennreal_ofReal
      ((measurable_product_projection e he).pow_const 2))
      (measurable_localizationBridgePair a)]
  rfl

/-- L² under the later output law gives genuine integrability on the coupling. -/
theorem integrable_localizationBridgeProjection_sq (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (e : E → E) (he : Measurable e)
    (hL2 : MemLp e 2 (Channel.outputLaw prior (u + Real.log (queryScale a)))) :
    Integrable (fun p => localizationBridgeProjection a e p ^ 2) (localizationCoupling prior u a) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_localizationBridgeProjection a e he).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mp
  rw [lintegral_localizationBridgeProjection_sq prior u a ha e he]
  exact (lintegral_ofReal_ne_top_iff_integrable (he.norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      ((memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2)

/-- Dimension-free exact squared projection equality on the actual source coupling. -/
theorem integral_localizationBridgeProjection_sq (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (e : E → E) (he : Measurable e)
    (hL2 : MemLp e 2 (Channel.outputLaw prior (u + Real.log (queryScale a)))) :
    ∫ p, localizationBridgeProjection a e p ^ 2 ∂localizationCoupling prior u a =
      ∫ z, ‖e z‖ ^ 2 ∂Channel.outputLaw prior (u + Real.log (queryScale a)) := by
  have hi := integrable_localizationBridgeProjection_sq prior u a ha e he hL2
  have hi₂ := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi₂.1,
    lintegral_localizationBridgeProjection_sq prior u a ha e he]

end SqrtDiffusion.Oracle
