import SqrtDiffusion.Posterior.AbsoluteHullDomination
import SqrtDiffusion.Posterior.TiltedHullControl.Core

/-! # Genuine tilt normalization using only absolute-mixture domination
The existing first-moment, normalization and weighted-exponential arguments are
reused with their actual weaker hypotheses. No L² or square-density conclusion
is inferred. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : Finset κ}
  {ψ : κ → Ω → ℝ} {α : κ → ℝ} {C₁ : ℝ} {H₀ : Ω → ℂ}
  {Θ : Ω → ℝ} {g : Ω → ℂ} {b θ D : ℝ}
variable (hdom : AbsoluteHullDomination μ t ψ α C₁ H₀)
  (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

theorem absolute_tilt_first_moment_le (hb : 8 * b * D ≤ θ) :
    Integrable (fun x => ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖) μ ∧
      (∫ x, ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖ ∂μ) ≤ C₁ * (16 * (b * D / θ)) := by
  have hB : 0 ≤ 16 * (b * D / θ) := by
    have := hmom.b_nonneg; have := hmom.θ_pos; have := hmom.one_le_D; positivity
  refine hdom.integral_mul_norm_le (F := fun x => ‖Complex.exp (g x) - 1‖)
    (hmom.g_measurable.cexp.sub measurable_const).norm (fun _ => norm_nonneg _) hB
    (fun k hk => ?_) (fun k hk => ?_)
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_norm_cexp_sub_one_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg
      hmom.g_measurable hmom.b_nonneg hmom.g_bound hmom.θ_pos hmom.one_le_D hb
      (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).1
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_norm_cexp_sub_one_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg
      hmom.g_measurable hmom.b_nonneg hmom.g_bound hmom.θ_pos hmom.one_le_D hb
      (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).2

theorem absolute_exp_weighted_moment_le {θ'' : ℝ} (hθ'' : θ'' + b ≤ θ) :
    Integrable (fun x => Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖) μ ∧
      (∫ x, Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖ ∂μ) ≤ C₁ * Real.exp D := by
  refine hdom.integral_mul_norm_le (F := fun x => Real.exp ((b + θ'') * Θ x))
    (measurable_const.mul hmom.Θ_measurable).exp (fun _ => Real.exp_nonneg _)
    (Real.exp_nonneg D) (fun k hk => ?_) (fun k hk => ?_)
  · exact integrable_exp_mul_of_le hmom.Θ_measurable hmom.Θ_nonneg (by linarith)
      (hmom.exp_integrable k hk)
  · exact (integral_exp_mul_le_of_le hmom.Θ_measurable hmom.Θ_nonneg (by linarith)
      (hmom.exp_integrable k hk)).trans (hmom.exp_moment k hk)

theorem absolute_tilted_partition_control (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) :
    Integrable (fun x => H₀ x * Complex.exp (g x)) μ ∧
      ‖partition μ (fun x => H₀ x * Complex.exp (g x)) - 1‖ ≤ 16 * C₁ * (b * D / θ) ∧
      (1 / 2 : ℝ) ≤ ‖partition μ (fun x => H₀ x * Complex.exp (g x))‖ := by
  have hH0int : Integrable H₀ μ := Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  have hmeas : Measurable (fun x => H₀ x * (Complex.exp (g x) - 1)) :=
    hdom.measurable.mul (hmom.g_measurable.cexp.sub measurable_const)
  have hnorm (x : Ω) : ‖H₀ x * (Complex.exp (g x) - 1)‖ = ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖ := by
    rw [norm_mul, mul_comm]
  have hI : Integrable (fun x => H₀ x * (Complex.exp (g x) - 1)) μ := by
    refine (absolute_tilt_first_moment_le hdom hmom hb).1.mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hnorm]
  have hw : (fun x => H₀ x * Complex.exp (g x)) =
      fun x => H₀ x + H₀ x * (Complex.exp (g x) - 1) := by
    funext x; ring
  have hwint : Integrable (fun x => H₀ x * Complex.exp (g x)) μ := by
    rw [hw]; exact hH0int.add hI
  have hpart : partition μ (fun x => H₀ x * Complex.exp (g x)) - 1 =
      ∫ x, H₀ x * (Complex.exp (g x) - 1) ∂μ := by
    simp only [partition]
    rw [hw, integral_add hH0int hI, h1]
    ring
  have hbound : ‖partition μ (fun x => H₀ x * Complex.exp (g x)) - 1‖ ≤
      16 * C₁ * (b * D / θ) := by
    rw [hpart]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [hnorm]
    have := (absolute_tilt_first_moment_le hdom hmom hb).2
    linarith
  refine ⟨hwint, hbound, ?_⟩
  have h := norm_sub_norm_le (1 : ℂ) (partition μ (fun x => H₀ x * Complex.exp (g x)))
  rw [norm_sub_rev, norm_one] at h
  linarith

theorem absolute_norm_tilted_normalizedDensity_le (hb : 8 * b * D ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1) (x : Ω) :
    ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤
      2 * (‖H₀ x‖ * Real.exp (b * Θ x)) := by
  obtain ⟨-, -, hZ⟩ := absolute_tilted_partition_control hdom hmom hb hsmall h1
  unfold normalizedDensity
  rw [norm_div, norm_mul]
  have hexp : ‖Complex.exp (g x)‖ ≤ Real.exp (b * Θ x) :=
    (norm_cexp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hmom.g_bound x))
  have hZpos : 0 < ‖partition μ (fun x => H₀ x * Complex.exp (g x))‖ := by linarith
  rw [div_le_iff₀ hZpos]
  have h0 : 0 ≤ ‖H₀ x‖ * Real.exp (b * Θ x) := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))]

theorem absolute_measurable_tilted_normalizedDensity :
    Measurable (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) :=
  (hdom.measurable.mul hmom.g_measurable.cexp).div_const _

theorem absolute_tilted_exp_moment (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) {θ'' : ℝ} (hθ'' : θ'' + b ≤ θ) :
    Integrable (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
        Real.exp (θ'' * Θ x)) μ ∧
      (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
        Real.exp (θ'' * Θ x) ∂μ) ≤ 2 * C₁ * Real.exp D := by
  obtain ⟨hi, hI⟩ := absolute_exp_weighted_moment_le hdom hmom hθ''
  have hpt (x : Ω) : ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
      Real.exp (θ'' * Θ x) ≤ 2 * (Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖) := by
    have h := absolute_norm_tilted_normalizedDensity_le hdom hmom hb hsmall h1 x
    have e : Real.exp ((b + θ'') * Θ x) = Real.exp (b * Θ x) * Real.exp (θ'' * Θ x) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (θ'' * Θ x))
    nlinarith [this]
  have hexpm : Measurable (fun x => Real.exp (θ'' * Θ x)) :=
    (measurable_const.mul hmom.Θ_measurable).exp
  have hm := (absolute_measurable_tilted_normalizedDensity hdom hmom).norm.mul hexpm
  have hint : Integrable (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
      Real.exp (θ'' * Θ x)) μ := by
    refine (hi.const_mul 2).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    exact hpt x
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x, 2 * (Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖) ∂μ := integral_mono hint (hi.const_mul 2) hpt
    _ = 2 * ∫ x, Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖ ∂μ := integral_const_mul _ _
    _ ≤ 2 * (C₁ * Real.exp D) := mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = 2 * C₁ * Real.exp D := by ring

end SqrtDiffusion.Posterior
