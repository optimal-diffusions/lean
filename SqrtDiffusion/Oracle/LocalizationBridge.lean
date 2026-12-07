import SqrtDiffusion.Oracle.LocalizationCoupling
import SqrtDiffusion.Posterior.GaussianLinearMoments

/-! # Actual localization Brownian bridge

The two Gaussian outputs retain the full product law. An arbitrary prior is
independent of both outputs because it is an untouched product factor.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The observation noise and its orthogonal bridge noise, with the source sign. -/
def gaussianBridgeRotation (ρ σ : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (ρ • ContinuousLinearMap.fst ℝ E E + σ • ContinuousLinearMap.snd ℝ E E).prod
    (σ • ContinuousLinearMap.fst ℝ E E - ρ • ContinuousLinearMap.snd ℝ E E)

@[simp] theorem gaussianBridgeRotation_apply (ρ σ : ℝ) (p : E × E) :
    gaussianBridgeRotation ρ σ p = (ρ • p.1 + σ • p.2, σ • p.1 - ρ • p.2) := rfl

private lemma dual_rotation_norm_sq (ρ σ : ℝ) (h : ρ ^ 2 + σ ^ 2 = 1)
    (L₀ L₁ : StrongDual ℝ E) :
    ‖ρ • L₀ + σ • L₁‖ ^ 2 + ‖σ • L₀ - ρ • L₁‖ ^ 2 = ‖L₀‖ ^ 2 + ‖L₁‖ ^ 2 := by
  let T := InnerProductSpace.toDual ℝ E
  let x := T.symm L₀
  let y := T.symm L₁
  have hx : T x = L₀ := T.apply_symm_apply L₀
  have hy : T y = L₁ := T.apply_symm_apply L₁
  have hT (r : ℝ) (z : E) : T (r • z) = r • T z := by
    ext t
    simp [T, InnerProductSpace.toDual_apply_apply]
  have hsum : T (ρ • x + σ • y) = ρ • L₀ + σ • L₁ := by
    rw [map_add, hT, hT, hx, hy]
  have hsub : T (σ • x - ρ • y) = σ • L₀ - ρ • L₁ := by
    rw [map_sub, hT, hT, hx, hy]
  rw [← hsum, ← hsub, ← hx, ← hy, T.norm_map, T.norm_map, T.norm_map, T.norm_map]
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  nlinarith

/-- The whole rotated pair has product Gaussian law, rather than just Gaussian marginals. -/
theorem measurePreserving_gaussianBridgeRotation (ρ σ : ℝ)
    (h : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (gaussianBridgeRotation (ι := ι) ρ σ) ((γ).prod γ) ((γ).prod γ) := by
  refine ⟨(gaussianBridgeRotation ρ σ).continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  have h₀ : (L.comp (gaussianBridgeRotation ρ σ)).comp (.inl ℝ E E) =
      ρ • L.comp (.inl ℝ E E) + σ • L.comp (.inr ℝ E E) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, gaussianBridgeRotation_apply]
    simp only [smul_zero, add_zero, sub_zero]
    change L (ρ • x, σ • x) = ρ * L (x, 0) + σ * L (0, x)
    rw [show (ρ • x, σ • x) = ρ • (x, (0 : E)) + σ • (0, x) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
    rfl
  have h₁ : (L.comp (gaussianBridgeRotation ρ σ)).comp (.inr ℝ E E) =
      σ • L.comp (.inl ℝ E E) - ρ • L.comp (.inr ℝ E E) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, gaussianBridgeRotation_apply]
    simp only [smul_zero, zero_add, zero_sub]
    change L (σ • x, -(ρ • x)) = σ * L (x, 0) - ρ * L (0, x)
    rw [show (σ • x, -(ρ • x)) = σ • (x, (0 : E)) - ρ • (0, x) by ext <;> simp]
    rw [map_sub, map_smul, map_smul]
    rfl
  rw [h₀, h₁]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  have hn := dual_rotation_norm_sq ρ σ h (L.comp (.inl ℝ E E)) (L.comp (.inr ℝ E E))
  rw [show -(‖ρ • L.comp (.inl ℝ E E) + σ • L.comp (.inr ℝ E E)‖ : ℂ) ^ 2 / 2 +
      -(‖σ • L.comp (.inl ℝ E E) - ρ • L.comp (.inr ℝ E E)‖ : ℂ) ^ 2 / 2 =
      -((‖ρ • L.comp (.inl ℝ E E) + σ • L.comp (.inr ℝ E E)‖ : ℂ) ^ 2 +
      (‖σ • L.comp (.inl ℝ E E) - ρ • L.comp (.inr ℝ E E)‖ : ℂ) ^ 2) / 2 by ring]
  exact_mod_cast (show -(‖ρ • L.comp (.inl ℝ E E) + σ • L.comp (.inr ℝ E E)‖ ^ 2 +
    ‖σ • L.comp (.inl ℝ E E) - ρ • L.comp (.inr ℝ E E)‖ ^ 2) / 2 =
    -‖L.comp (.inl ℝ E E)‖ ^ 2 / 2 + -‖L.comp (.inr ℝ E E)‖ ^ 2 / 2 by rw [hn]; ring)

/-- Map a signal and two independent noises to an observation and untouched noise. -/
private theorem observation_noise_product (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) :
    (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
      (Real.exp u • p.1 + p.2.1, p.2.2)) = (Channel.outputLaw prior u).prod γ := by
  have h := Measure.map_prod_map (prior.prod γ) γ
    (f := fun p : E × E => Real.exp u • p.1 + p.2) (g := id)
    (by fun_prop) measurable_id
  rw [Measure.map_id] at h
  rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact h.symm

/-- Source normalization for a general positive scale factor. -/
def scaledGaussianBridgeRotation (v a : ℝ) : (E × E) →L[ℝ] (E × E) :=
  gaussianBridgeRotation (v / Real.sqrt (v ^ 2 + a)) (Real.sqrt a / Real.sqrt (v ^ 2 + a))

theorem measurePreserving_scaledGaussianBridgeRotation (v a : ℝ) (hv : 0 < v) (ha : 0 < a) :
    MeasurePreserving (scaledGaussianBridgeRotation (ι := ι) v a) ((γ).prod γ) ((γ).prod γ) := by
  apply measurePreserving_gaussianBridgeRotation
  have hw : 0 < Real.sqrt (v ^ 2 + a) := Real.sqrt_pos.mpr (by positivity)
  rw [div_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity : 0 ≤ v ^ 2 + a)]
  field_simp

/-- Actual source generative later observation and bridge on the three independent factors. -/
def generativeLocalizationBridge (s v a : ℝ) (p : E × (E × E)) : E × E :=
  (Real.sqrt (v ^ 2 + a) • (Real.exp s • p.1) + (scaledGaussianBridgeRotation v a p.2).1,
    (scaledGaussianBridgeRotation v a p.2).2)

theorem generativeLocalizationBridge_product (prior : Measure E) [IsProbabilityMeasure prior]
    (s v a : ℝ) (hv : 0 < v) (ha : 0 < a) :
    (prior.prod ((γ).prod γ)).map (generativeLocalizationBridge s v a) =
      (Channel.outputLaw prior (s + Real.log (Real.sqrt (v ^ 2 + a)))).prod γ := by
  have hw : 0 < Real.sqrt (v ^ 2 + a) := Real.sqrt_pos.mpr (by positivity)
  have hprod := ((MeasurePreserving.id prior).prod
    (measurePreserving_scaledGaussianBridgeRotation (ι := ι) v a hv ha)).map_eq
  have htime : Real.exp (s + Real.log (Real.sqrt (v ^ 2 + a))) =
      Real.sqrt (v ^ 2 + a) * Real.exp s := by
    rw [Real.exp_add, Real.exp_log hw]
    ring
  calc
    _ = ((prior.prod ((γ).prod γ)).map (Prod.map id (scaledGaussianBridgeRotation v a))).map
        (fun p : E × (E × E) =>
          (Real.exp (s + Real.log (Real.sqrt (v ^ 2 + a))) • p.1 + p.2.1, p.2.2)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      simp only [generativeLocalizationBridge, Function.comp_def, Prod.map, id_eq, htime, smul_smul]
    _ = _ := by rw [hprod]; exact observation_noise_product prior _

/-- The Brownian bridge extracted from the two observations, paired with the later one. -/
def localizationBridgePair (a : ℝ) (p : E × E) : E × E :=
  (p.2, (Real.sqrt a)⁻¹ • (queryScale a • p.1 - p.2))

lemma measurable_localizationBridgePair (a : ℝ) :
    Measurable (localizationBridgePair (ι := ι) a) := by
  unfold localizationBridgePair
  fun_prop

/-- Actual localization observation and bridge have exactly product law for every prior. -/
theorem localizationCoupling_bridge_product (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) :
    (localizationCoupling prior u a).map (localizationBridgePair a) =
      (Channel.outputLaw prior (u + Real.log (queryScale a))).prod γ := by
  let b := queryScale a
  let r := gaussianBridgeRotation (ι := ι) b⁻¹ (Real.sqrt a * b⁻¹)
  have hbpos : 0 < b := queryScale_pos ha
  have hbsq : b ^ 2 = 1 + a := queryScale_sq ha
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hrot : b⁻¹ ^ 2 + (Real.sqrt a * b⁻¹) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt ha.le, inv_pow]
    field_simp [hbpos.ne']
    nlinarith [hbsq]
  have hprod : (prior.prod ((γ).prod γ)).map (Prod.map id r) = prior.prod ((γ).prod γ) :=
    ((MeasurePreserving.id prior).prod (measurePreserving_gaussianBridgeRotation _ _ hrot)).map_eq
  have htime : Real.exp (u + Real.log b) = b * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hbpos]
    ring
  have hcoef : b⁻¹ * (1 + a) = b := by
    rw [← hbsq]
    field_simp
  have hbridge : (Real.sqrt a)⁻¹ * (b - b⁻¹) = Real.sqrt a * b⁻¹ := by
    field_simp [hsa, hbpos.ne']
    nlinarith [Real.sq_sqrt ha.le, hbsq]
  rw [localizationCoupling_eq_map, Measure.map_map (measurable_localizationBridgePair a)
    (by unfold coupledQuery estimateQuery; fun_prop)]
  calc
    _ = ((prior.prod ((γ).prod γ)).map (Prod.map id r)).map
        (fun p : E × (E × E) => (Real.exp (u + Real.log b) • p.1 + p.2.1, p.2.2)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      apply Prod.ext
      · change coupledQuery u a (Real.exp u • p.1 + p.2.1) p.1 p.2.2 = _
        simp only [coupledQuery, estimateQuery, htime, r]
        dsimp [b]
        module_nf
        have hc : (queryScale a)⁻¹ * Real.exp u +
            (queryScale a)⁻¹ * Real.exp u * a = queryScale a * Real.exp u := by
          change b⁻¹ * Real.exp u + b⁻¹ * Real.exp u * a = b * Real.exp u
          nlinarith [congrArg (fun t : ℝ => t * Real.exp u) hcoef]
        rw [hc]
      · change (Real.sqrt a)⁻¹ •
          (b • (Real.exp u • p.1 + p.2.1) -
            coupledQuery u a (Real.exp u • p.1 + p.2.1) p.1 p.2.2) = _
        simp only [coupledQuery, estimateQuery, r]
        change _ = (Real.sqrt a * b⁻¹) • p.2.1 - b⁻¹ • p.2.2
        have hsignal : (Real.sqrt a)⁻¹ *
            (b * Real.exp u - b⁻¹ * Real.exp u - a * b⁻¹ * Real.exp u) = 0 := by
          have hc := congrArg (fun t : ℝ => t * Real.exp u) hcoef
          rw [show b * Real.exp u - b⁻¹ * Real.exp u - a * b⁻¹ * Real.exp u =
            (b - b⁻¹ * (1 + a)) * Real.exp u by ring, hcoef]
          simp
        have hnoise : (Real.sqrt a)⁻¹ * b⁻¹ * Real.sqrt a = b⁻¹ := by
          field_simp
        dsimp [b] at hsignal hnoise hbridge ⊢
        module_nf
        ring_nf at hsignal hnoise hbridge
        rw [hsignal, hnoise, hbridge]
        simp
    _ = _ := by rw [hprod]; exact observation_noise_product prior _

end SqrtDiffusion.Oracle
