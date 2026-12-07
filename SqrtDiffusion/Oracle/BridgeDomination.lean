import SqrtDiffusion.Oracle.BridgeScoreTransfer
import SqrtDiffusion.Tests.MixedTimeQueries

/-! # Conditional bridge transfer on unnormalized retained histories

Joint domination is a premise supplied by the actual pre-draw construction.
The displacement remains a history variable, and retained mass is never divided out.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι

/-- Actual bridge at a nominal point displaced from its reference point. -/
def shiftedLocalizationBridge (a : ℝ) (barX Q Δ : Ω → E) (ω : Ω) : E :=
  (Real.sqrt a)⁻¹ • (queryScale a • (barX ω + Δ ω) - Q ω)

/-- The scaled displacement that enters the bridge projection. -/
def bridgeDisplacement (a : ℝ) (Δ : Ω → E) (ω : Ω) : E :=
  (Real.sqrt a)⁻¹ • (queryScale a • Δ ω)

omit [Fintype ι] [MeasurableSpace Ω] in
/-- The reference bridge and displacement retain their exact coefficients. -/
theorem shiftedLocalizationBridge_eq (a : ℝ) (barX Q Δ : Ω → E) (ω : Ω) :
    shiftedLocalizationBridge a barX Q Δ ω =
      (Real.sqrt a)⁻¹ • (queryScale a • barX ω - Q ω) + bridgeDisplacement a Δ ω := by
  unfold shiftedLocalizationBridge bridgeDisplacement
  module

lemma measurable_shiftedLocalizationBridge (a : ℝ) (barX Q Δ : Ω → E)
    (hb : Measurable barX) (hq : Measurable Q) (hΔ : Measurable Δ) :
    Measurable (shiftedLocalizationBridge a barX Q Δ) := by
  exact ((hb.add hΔ).const_smul (queryScale a) |>.sub hq).const_smul (Real.sqrt a)⁻¹

/-- The actual shifted scalar score projection. -/
def shiftedBridgeProjection (a : ℝ) (barX Q Δ : Ω → E) (e : E → E) (ω : Ω) : ℝ :=
  ⟪shiftedLocalizationBridge a barX Q Δ ω, e (Q ω)⟫

lemma measurable_shiftedBridgeProjection (a : ℝ) (barX Q Δ : Ω → E) (e : E → E)
    (hb : Measurable barX) (hq : Measurable Q) (hΔ : Measurable Δ) (he : Measurable e) :
    Measurable (shiftedBridgeProjection a barX Q Δ e) :=
  continuous_inner.measurable.comp
    ((measurable_shiftedLocalizationBridge a barX Q Δ hb hq hΔ).prodMk (he.comp hq))

omit [Fintype ι] in
private theorem joint_lintegral_transfer (μ : Measure Ω) (barX Q : Ω → E)
    (hb : Measurable barX) (hq : Measurable Q) (ν : Measure (E × E)) (C : ℝ≥0∞)
    (hdom : μ.map (fun ω => (barX ω, Q ω)) ≤ C • ν)
    (f : E × E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (barX ω, Q ω) ∂μ ≤ C * ∫⁻ p, f p ∂ν := by
  rw [← lintegral_map hf (hb.prodMk hq), ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hdom le_rfl

/-- Conditional nonnegative transfer; it does not claim domination for uninstantiated algorithm data. -/
theorem lintegral_shiftedBridgeProjection_sq_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure Ω) (u a Cdom Bδ : ℝ) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (barX Q Δ : Ω → E) (hb : Measurable barX) (hq : Measurable Q) (_hΔ : Measurable Δ)
    (e : E → E) (he : Measurable e)
    (hdom : μ.map (fun ω => (barX ω, Q ω)) ≤ ENNReal.ofReal Cdom • localizationCoupling prior u a)
    (hmargin : ∀ᵐ ω ∂μ, ‖bridgeDisplacement a Δ ω‖ ^ 2 ≤ Bδ) :
    ∫⁻ ω, ENNReal.ofReal (shiftedBridgeProjection a barX Q Δ e ω ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * Cdom * (1 + Bδ)) *
        ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂Channel.outputLaw prior (u + Real.log (queryScale a)) := by
  let f : E × E → ℝ≥0∞ := fun p => ENNReal.ofReal (localizationBridgeProjection a e p ^ 2)
  let k : E × E → ℝ≥0∞ := fun p => ENNReal.ofReal (‖e p.2‖ ^ 2)
  have hf : Measurable f := (measurable_localizationBridgeProjection a e he).pow_const 2 |>.ennreal_ofReal
  have hk : Measurable k := ((he.comp measurable_snd).norm.pow_const 2).ennreal_ofReal
  have hF := joint_lintegral_transfer μ barX Q hb hq _ (ENNReal.ofReal Cdom) hdom f hf
  have hK := joint_lintegral_transfer μ barX Q hb hq _ (ENNReal.ofReal Cdom) hdom k hk
  have hFeq : ∫⁻ p, f p ∂localizationCoupling prior u a =
      ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂Channel.outputLaw prior (u + Real.log (queryScale a)) :=
    lintegral_localizationBridgeProjection_sq prior u a ha e he
  have hKeq : ∫⁻ p, k p ∂localizationCoupling prior u a =
      ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂Channel.outputLaw prior (u + Real.log (queryScale a)) := by
    rw [← localizationCoupling_second_marginal prior u a ha,
      lintegral_map ((he.norm.pow_const 2).ennreal_ofReal) measurable_snd]
  rw [hFeq] at hF
  rw [hKeq] at hK
  have hpoint : ∀ᵐ ω ∂μ, ENNReal.ofReal (shiftedBridgeProjection a barX Q Δ e ω ^ 2) ≤
      (2 : ℝ≥0∞) * f (barX ω, Q ω) + ENNReal.ofReal (2 * Bδ) * k (barX ω, Q ω) := by
    filter_upwards [hmargin] with ω hω
    have hcs : ⟪bridgeDisplacement a Δ ω, e (Q ω)⟫ ^ 2 ≤ Bδ * ‖e (Q ω)‖ ^ 2 := by
      have hc := real_inner_mul_inner_self_le (bridgeDisplacement a Δ ω) (e (Q ω))
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right hω (sq_nonneg _))
    have hsq : shiftedBridgeProjection a barX Q Δ e ω ^ 2 ≤
        2 * localizationBridgeProjection a e (barX ω, Q ω) ^ 2 + 2 * Bδ * ‖e (Q ω)‖ ^ 2 := by
      unfold shiftedBridgeProjection
      rw [shiftedLocalizationBridge_eq, inner_add_left]
      change (localizationBridgeProjection a e (barX ω, Q ω) +
        ⟪bridgeDisplacement a Δ ω, e (Q ω)⟫) ^ 2 ≤ _
      nlinarith [sq_nonneg (localizationBridgeProjection a e (barX ω, Q ω) -
        ⟪bridgeDisplacement a Δ ω, e (Q ω)⟫)]
    have h := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Bδ)] at h
    simpa only [ENNReal.ofReal_ofNat, f, k] using h
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) * f (barX ω, Q ω) +
        ENNReal.ofReal (2 * Bδ) * k (barX ω, Q ω) ∂μ := lintegral_mono_ae hpoint
    _ = 2 * (∫⁻ ω, f (barX ω, Q ω) ∂μ) +
        ENNReal.ofReal (2 * Bδ) * (∫⁻ ω, k (barX ω, Q ω) ∂μ) := by
      have hl : Measurable (fun ω => (2 : ℝ≥0∞) * f (barX ω, Q ω)) :=
        measurable_const.mul (hf.comp (hb.prodMk hq))
      rw [lintegral_add_left hl,
        lintegral_const_mul 2 (show Measurable (fun ω => f (barX ω, Q ω)) from hf.comp (hb.prodMk hq)),
        lintegral_const_mul _ (show Measurable (fun ω => k (barX ω, Q ω)) from hk.comp (hb.prodMk hq))]
    _ ≤ 2 * (ENNReal.ofReal Cdom * _) + ENNReal.ofReal (2 * Bδ) * (ENNReal.ofReal Cdom * _) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      congr 1
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Bδ),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Genuine L² produces integrability and the real retained squared-error bound. -/
theorem shiftedBridgeProjection_sq_integrable_bound (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure Ω) (u a Cdom Bδ ε : ℝ) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (barX Q Δ : Ω → E) (hb : Measurable barX) (hq : Measurable Q) (hΔ : Measurable Δ)
    (e : E → E) (he : Measurable e)
    (hdom : μ.map (fun ω => (barX ω, Q ω)) ≤ ENNReal.ofReal Cdom • localizationCoupling prior u a)
    (hmargin : ∀ᵐ ω ∂μ, ‖bridgeDisplacement a Δ ω‖ ^ 2 ≤ Bδ)
    (hL2 : MemLp e 2 (Channel.outputLaw prior (u + Real.log (queryScale a))))
    (herror : ∫ z, ‖e z‖ ^ 2 ∂Channel.outputLaw prior (u + Real.log (queryScale a)) ≤ ε ^ 2) :
    Integrable (fun ω => shiftedBridgeProjection a barX Q Δ e ω ^ 2) μ ∧
      ∫ ω, shiftedBridgeProjection a barX Q Δ e ω ^ 2 ∂μ ≤ 2 * Cdom * (1 + Bδ) * ε ^ 2 := by
  have hm := (measurable_shiftedBridgeProjection a barX Q Δ e hb hq hΔ he).pow_const 2
  have hi₂ := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have hE : (∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2)
      ∂Channel.outputLaw prior (u + Real.log (queryScale a))) ≤ ENNReal.ofReal (ε ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi₂ (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal herror
  have hbound : (∫⁻ ω, ENNReal.ofReal (shiftedBridgeProjection a barX Q Δ e ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * Cdom * (1 + Bδ) * ε ^ 2) := by
    have h := lintegral_shiftedBridgeProjection_sq_le prior μ u a Cdom Bδ ha hC hB
      barX Q Δ hb hq hΔ e he hdom hmargin
    apply (h.trans (mul_le_mul' le_rfl hE)).trans_eq
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Cdom * (1 + Bδ))]
  have hi : Integrable (fun ω => shiftedBridgeProjection a barX Q Δ e ω ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi.1]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Cdom * (1 + Bδ) * ε ^ 2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

omit [Fintype ι] [MeasurableSpace Ω] in
/-- Exact source-scale identification, `alpha=a/v²`, for the shifted bridge. -/
theorem shiftedLocalizationBridge_scaled_source (v a : ℝ) (hv : 0 < v) (ha : 0 < a)
    (barX Q Δ : Ω → E) (ω : Ω) :
    shiftedLocalizationBridge (a / v ^ 2) barX Q Δ ω =
      (Real.sqrt a)⁻¹ • (Tests.mixedTimeQueryScale v a • (barX ω + Δ ω) - v • Q ω) := by
  have hb : queryScale (a / v ^ 2) = Tests.mixedTimeQueryScale v a / v := by
    rw [Tests.mixedTimeQueryScale_eq hv ha]
    field_simp
  unfold shiftedLocalizationBridge
  rw [Tests.sqrt_mixedTimePrecision hv ha, hb]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hv.ne', (Real.sqrt_pos.mpr ha).ne']

omit [Fintype ι] [MeasurableSpace Ω] in
/-- The source displacement is exactly `w Delta / sqrt(a)`. -/
theorem bridgeDisplacement_scaled_source (v a : ℝ) (hv : 0 < v) (ha : 0 < a)
    (Δ : Ω → E) (ω : Ω) :
    bridgeDisplacement (a / v ^ 2) Δ ω =
      (Real.sqrt a)⁻¹ • (Tests.mixedTimeQueryScale v a • Δ ω) := by
  have hb : queryScale (a / v ^ 2) = Tests.mixedTimeQueryScale v a / v := by
    rw [Tests.mixedTimeQueryScale_eq hv ha]
    field_simp
  unfold bridgeDisplacement
  rw [Tests.sqrt_mixedTimePrecision hv ha, hb]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hv.ne', (Real.sqrt_pos.mpr ha).ne']

end SqrtDiffusion.Oracle
