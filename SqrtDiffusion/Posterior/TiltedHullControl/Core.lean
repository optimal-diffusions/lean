import SqrtDiffusion.Posterior.TiltedHullControl.TiltIntegrals
import SqrtDiffusion.Posterior.TiltedHullControl.Domination
import SqrtDiffusion.Posterior.NormalizedTilt
import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import SqrtDiffusion.Posterior.InterpolationCovariance

/-!
# The tilted interpolation likelihood: normalization, L² size and exponential moments

Abstract core of the proof of `lem:trajectory-neighborhood`(a),(b) from the point
where the interpolation likelihood `H₀` is controlled.  With the tilt exponent `g`
(for the Euler offset `g = c ⟨r, U⟩`), the partition `Z_g = ∫ H₀ e^g` and the
normalized likelihood `H_u = H₀ e^g / Z_g`, we prove
`|Z_g - 1| ≤ 1/2`, an L² bound for `H_u - 1`, and a weighted exponential moment
for `|H_u|`.  Hypotheses: `HullDomination` for `H₀`, the exponential moment of the
statistic `Θ` at every tested law, and smallness of the tilt.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : Finset κ}
  {ψ : κ → Ω → ℝ} {α β : κ → ℝ} {C₁ C₂ : ℝ} {H₀ : Ω → ℂ}

/-- The exponential moment hypotheses at every tested law `ν_k = ψ_k μ`
(`eq:common-exp-moment`) and the size of the tilt exponent `g`: `‖g‖ ≤ b Θ`. -/
structure TiltedMoments (μ : Measure Ω) (t : Finset κ) (ψ : κ → Ω → ℝ) (Θ : Ω → ℝ)
    (g : Ω → ℂ) (b θ D : ℝ) : Prop where
  Θ_measurable : Measurable Θ
  Θ_nonneg : ∀ x, 0 ≤ Θ x
  g_measurable : Measurable g
  b_nonneg : 0 ≤ b
  g_bound : ∀ x, ‖g x‖ ≤ b * Θ x
  θ_pos : 0 < θ
  one_le_D : 1 ≤ D
  exp_integrable : ∀ k ∈ t,
    Integrable (fun x => Real.exp (θ * Θ x)) (positiveWeightMeasure μ (ψ k))
  exp_moment : ∀ k ∈ t,
    (∫ x, Real.exp (θ * Θ x) ∂positiveWeightMeasure μ (ψ k)) ≤ Real.exp D

variable {Θ : Ω → ℝ} {g : Ω → ℂ} {b θ D : ℝ}

section Transfer

variable (hdom : HullDomination μ t ψ α β C₁ C₂ H₀) (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

/-- `∫ ‖e^g - 1‖ |H₀| ≤ 16 C₁ (bD/θ)`. -/
theorem tilt_first_moment_le (hb : 8 * b * D ≤ θ) :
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

/-- `∫ ‖e^g - 1‖² |H₀|² ≤ 112 C₂ (bD/θ)²`. -/
theorem tilt_second_moment_le (hb : 8 * b * D ≤ θ) :
    Integrable (fun x => ‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2) μ ∧
      (∫ x, ‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2 ∂μ) ≤ C₂ * (112 * (b * D / θ) ^ 2) := by
  have hB : 0 ≤ 112 * (b * D / θ) ^ 2 := by positivity
  refine hdom.integral_mul_norm_sq_le (F := fun x => ‖Complex.exp (g x) - 1‖ ^ 2)
    ((hmom.g_measurable.cexp.sub measurable_const).norm.pow_const 2)
    (fun _ => sq_nonneg _) hB (fun k hk => ?_) (fun k hk => ?_)
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_sq_norm_cexp_sub_one_le_of_exponential_moment_sq hmom.Θ_measurable
      hmom.Θ_nonneg hmom.g_measurable hmom.b_nonneg hmom.g_bound hmom.θ_pos hmom.one_le_D hb
      (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).1
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_sq_norm_cexp_sub_one_le_of_exponential_moment_sq hmom.Θ_measurable
      hmom.Θ_nonneg hmom.g_measurable hmom.b_nonneg hmom.g_bound hmom.θ_pos hmom.one_le_D hb
      (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).2

omit hmom in
/-- The mass of `|H₀|`: `∫ |H₀| ≤ C₁`. -/
theorem norm_mass_le : Integrable (fun x => ‖H₀ x‖) μ ∧ (∫ x, ‖H₀ x‖ ∂μ) ≤ C₁ := by
  have h := hdom.integral_mul_norm_le (F := fun _ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one) (B := 1) zero_le_one
    (fun k hk => by have := hdom.isProbabilityMeasure_testedLaw hk; exact integrable_const _)
    (fun k hk => by have := hdom.isProbabilityMeasure_testedLaw hk; simp)
  simpa using h

/-- Weighted exponential moments against `|H₀|`: for `θ'' + b ≤ θ`,
`∫ exp((b+θ'')Θ) |H₀| ≤ C₁ e^D`. -/
theorem exp_weighted_moment_le {θ'' : ℝ} (hθ'' : θ'' + b ≤ θ) :
    Integrable (fun x => Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖) μ ∧
      (∫ x, Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖ ∂μ) ≤ C₁ * Real.exp D := by
  refine hdom.integral_mul_norm_le (F := fun x => Real.exp ((b + θ'') * Θ x))
    (measurable_const.mul hmom.Θ_measurable).exp (fun _ => Real.exp_nonneg _)
    (Real.exp_nonneg D) (fun k hk => ?_) (fun k hk => ?_)
  · exact integrable_exp_mul_of_le hmom.Θ_measurable hmom.Θ_nonneg (by linarith)
      (hmom.exp_integrable k hk)
  · exact (integral_exp_mul_le_of_le hmom.Θ_measurable hmom.Θ_nonneg (by linarith)
      (hmom.exp_integrable k hk)).trans (hmom.exp_moment k hk)

/-- The tail weight against `|H₀|`: `∫ Θ e^{bΘ} 1_{Θ ≥ R} |H₀| ≤ C₁ (4/θ) e^{D - θR/4}`. -/
theorem tail_weighted_moment_le (R : ℝ) (hbθ : b ≤ θ / 2) :
    Integrable (fun x => weightedExpTail Θ 1 b R x * ‖H₀ x‖) μ ∧
      (∫ x, weightedExpTail Θ 1 b R x * ‖H₀ x‖ ∂μ) ≤
        C₁ * (4 / θ * Real.exp (D - θ / 4 * R)) := by
  have hθ := hmom.θ_pos
  refine hdom.integral_mul_norm_le (F := weightedExpTail Θ 1 b R)
    (measurable_weightedExpTail hmom.Θ_measurable 1 b R)
    (weightedExpTail_nonneg hmom.Θ_nonneg 1 b R) (by positivity) (fun k hk => ?_) (fun k hk => ?_)
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_weightedExpTail_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg R
      hθ hbθ (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).1
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_weightedExpTail_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg R
      hθ hbθ (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).2

end Transfer

section Normalization

/-- Normalization amplifies the L² perturbation by at most four when `|Z| ≥ 1/2`. -/
theorem integral_sq_norm_normalizedDensity_sub_one_le_four_of_half_le [IsProbabilityMeasure μ]
    {w : Ω → ℂ} (hw : MemLp (fun x => w x - 1) 2 μ) (hZ : (1 / 2 : ℝ) ≤ ‖partition μ w‖) :
    (∫ x, ‖normalizedDensity μ w x - 1‖ ^ 2 ∂μ) ≤ 4 * ∫ x, ‖w x - 1‖ ^ 2 ∂μ := by
  have hZ0 : partition μ w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hZ
    norm_num at hZ
  have hi : ‖partition μ w‖⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hZ
    simpa using h
  have hi2 : (‖partition μ w‖⁻¹) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hi 2
    norm_num at h ⊢
    exact h
  simp_rw [normalizedDensity_sub_one hZ0, norm_div, div_pow]
  rw [integral_div]
  calc
    (∫ x, ‖w x - partition μ w‖ ^ 2 ∂μ) / ‖partition μ w‖ ^ 2 ≤
        (∫ x, ‖w x - 1‖ ^ 2 ∂μ) / ‖partition μ w‖ ^ 2 :=
      div_le_div_of_nonneg_right (integral_norm_sub_partition_sq_le hw) (sq_nonneg _)
    _ = (∫ x, ‖w x - 1‖ ^ 2 ∂μ) * (‖partition μ w‖⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    _ ≤ (∫ x, ‖w x - 1‖ ^ 2 ∂μ) * 4 :=
      mul_le_mul_of_nonneg_left hi2 (integral_nonneg fun _ => sq_nonneg _)
    _ = 4 * ∫ x, ‖w x - 1‖ ^ 2 ∂μ := mul_comm _ _

variable [IsProbabilityMeasure μ] (hdom : HullDomination μ t ψ α β C₁ C₂ H₀)
  (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

omit [IsProbabilityMeasure μ] in
/-- `Z_g = ∫ H₀ e^g` is within `16 C₁ bD/θ` of one, hence has modulus at least `1/2`. -/
theorem tilted_partition_control (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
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
    refine (tilt_first_moment_le hdom hmom hb).1.mono' hmeas.aestronglyMeasurable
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
    have := (tilt_first_moment_le hdom hmom hb).2
    linarith
  refine ⟨hwint, hbound, ?_⟩
  have h := norm_sub_norm_le (1 : ℂ) (partition μ (fun x => H₀ x * Complex.exp (g x)))
  rw [norm_sub_rev, norm_one] at h
  linarith

omit [IsProbabilityMeasure μ] in
/-- Pointwise: `|H_u| ≤ 2 |H₀| e^{bΘ}`. -/
theorem norm_tilted_normalizedDensity_le (hb : 8 * b * D ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1) (x : Ω) :
    ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤
      2 * (‖H₀ x‖ * Real.exp (b * Θ x)) := by
  obtain ⟨-, -, hZ⟩ := tilted_partition_control hdom hmom hb hsmall h1
  unfold normalizedDensity
  rw [norm_div, norm_mul]
  have hexp : ‖Complex.exp (g x)‖ ≤ Real.exp (b * Θ x) :=
    (norm_cexp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hmom.g_bound x))
  have hZpos : 0 < ‖partition μ (fun x => H₀ x * Complex.exp (g x))‖ := by linarith
  rw [div_le_iff₀ hZpos]
  have h0 : 0 ≤ ‖H₀ x‖ * Real.exp (b * Θ x) := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))]

omit [IsProbabilityMeasure μ] in
/-- The normalized tilted likelihood is measurable. -/
theorem measurable_tilted_normalizedDensity :
    Measurable (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) :=
  (hdom.measurable.mul hmom.g_measurable.cexp).div_const _

/-- L² control: `‖H_u - 1‖² ≤ 8 ‖H₀ - 1‖² + 896 C₂ (bD/θ)²`. -/
theorem tilted_normalizedDensity_L2 (hb : 8 * b * D ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1) {η₀ : ℝ}
    (hL2 : MemLp (fun x => H₀ x - 1) 2 μ) (hη : (∫ x, ‖H₀ x - 1‖ ^ 2 ∂μ) ≤ η₀) :
    MemLp (fun x => normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x - 1) 2 μ ∧
      (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x - 1‖ ^ 2 ∂μ) ≤
        8 * η₀ + 896 * C₂ * (b * D / θ) ^ 2 := by
  obtain ⟨-, -, hZ⟩ := tilted_partition_control hdom hmom hb hsmall h1
  obtain ⟨hint2, hI2⟩ := tilt_second_moment_le hdom hmom hb
  have hmeas : Measurable (fun x => H₀ x * (Complex.exp (g x) - 1)) :=
    hdom.measurable.mul (hmom.g_measurable.cexp.sub measurable_const)
  have hnorm2 (x : Ω) :
      ‖H₀ x * (Complex.exp (g x) - 1)‖ ^ 2 = ‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2 := by
    rw [norm_mul, mul_pow, mul_comm]
  have hL2b : MemLp (fun x => H₀ x * (Complex.exp (g x) - 1)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    simp_rw [hnorm2]
    exact hint2
  have hdecomp (x : Ω) : H₀ x * Complex.exp (g x) - 1 =
      (H₀ x - 1) + H₀ x * (Complex.exp (g x) - 1) := by ring
  have hwL2 : MemLp (fun x => H₀ x * Complex.exp (g x) - 1) 2 μ := by
    simp_rw [hdecomp]
    exact hL2.add hL2b
  refine ⟨?_, ?_⟩
  · have hHw := memLp_normalizedDensity (memLp_of_memLp_sub_one hwL2)
    exact hHw.sub (memLp_const (1 : ℂ))
  · refine (integral_sq_norm_normalizedDensity_sub_one_le_four_of_half_le hwL2 hZ).trans ?_
    have hA : Integrable (fun x => ‖H₀ x - 1‖ ^ 2) μ := hL2.integrable_norm_pow (by norm_num)
    have hB : Integrable (fun x => ‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2) μ := hint2
    have hpt (x : Ω) : ‖H₀ x * Complex.exp (g x) - 1‖ ^ 2 ≤
        2 * ‖H₀ x - 1‖ ^ 2 + 2 * (‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2) := by
      rw [hdecomp x, ← hnorm2 x]
      have h := norm_add_le (H₀ x - 1) (H₀ x * (Complex.exp (g x) - 1))
      have h0 := norm_nonneg (H₀ x - 1)
      have h0' := norm_nonneg (H₀ x * (Complex.exp (g x) - 1))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [sq_nonneg (‖H₀ x - 1‖ - ‖H₀ x * (Complex.exp (g x) - 1)‖)]
    have hint : Integrable (fun x => ‖H₀ x * Complex.exp (g x) - 1‖ ^ 2) μ :=
      hwL2.integrable_norm_pow (by norm_num)
    have hmaj : Integrable
        (fun x => 2 * ‖H₀ x - 1‖ ^ 2 + 2 * (‖Complex.exp (g x) - 1‖ ^ 2 * ‖H₀ x‖ ^ 2)) μ :=
      (hA.const_mul 2).add (hB.const_mul 2)
    have h := integral_mono hint hmaj hpt
    rw [integral_add (hA.const_mul 2) (hB.const_mul 2), integral_const_mul,
      integral_const_mul] at h
    have h' : (∫ x, ‖H₀ x * Complex.exp (g x) - 1‖ ^ 2 ∂μ) ≤
        2 * η₀ + 2 * (C₂ * (112 * (b * D / θ) ^ 2)) :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left hη (by norm_num))
        (mul_le_mul_of_nonneg_left hI2 (by norm_num)))
    nlinarith

omit [IsProbabilityMeasure μ] in
/-- The weighted exponential moment: `∫ |H_u| e^{θ''Θ} ≤ 2 C₁ e^D` for `θ'' + b ≤ θ`. -/
theorem tilted_exp_moment (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) {θ'' : ℝ} (hθ'' : θ'' + b ≤ θ) :
    Integrable (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
        Real.exp (θ'' * Θ x)) μ ∧
      (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
        Real.exp (θ'' * Θ x) ∂μ) ≤ 2 * C₁ * Real.exp D := by
  obtain ⟨hi, hI⟩ := exp_weighted_moment_le hdom hmom hθ''
  have hpt (x : Ω) : ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ *
      Real.exp (θ'' * Θ x) ≤ 2 * (Real.exp ((b + θ'') * Θ x) * ‖H₀ x‖) := by
    have h := norm_tilted_normalizedDensity_le hdom hmom hb hsmall h1 x
    have e : Real.exp ((b + θ'') * Θ x) = Real.exp (b * Θ x) * Real.exp (θ'' * Θ x) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (θ'' * Θ x))
    nlinarith [this]
  have hexpm : Measurable (fun x => Real.exp (θ'' * Θ x)) :=
    (measurable_const.mul hmom.Θ_measurable).exp
  have hm := (measurable_tilted_normalizedDensity hdom hmom).norm.mul hexpm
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

end Normalization

section Covariance

open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [IsProbabilityMeasure μ]
  (hdom : HullDomination μ t ψ α β C₁ C₂ H₀) (hmom : TiltedMoments μ t ψ Θ g b θ D)

include hdom hmom

omit [IsProbabilityMeasure μ] in
/-- Pointwise: `|H_u| ≤ 2 |H₀ e^g|`. -/
theorem norm_tilted_normalizedDensity_le_two (hb : 8 * b * D ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1) (x : Ω) :
    ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤
      2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖) := by
  obtain ⟨-, -, hZ⟩ := tilted_partition_control hdom hmom hb hsmall h1
  unfold normalizedDensity
  rw [norm_div, norm_mul]
  have hZpos : 0 < ‖partition μ (fun x => H₀ x * Complex.exp (g x))‖ := by linarith
  rw [div_le_iff₀ hZpos]
  have hexp : ‖Complex.exp (g x)‖ ≤ 1 + ‖Complex.exp (g x) - 1‖ := by
    have := norm_add_le (Complex.exp (g x) - 1) 1
    simpa [add_comm] using this
  have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))
  nlinarith [norm_nonneg (H₀ x), norm_nonneg (Complex.exp (g x) - 1),
    mul_nonneg (norm_nonneg (H₀ x)) (norm_nonneg (Complex.exp (g x) - 1))]

omit [IsProbabilityMeasure μ] in
/-- Covariance control by the split at `Θ₀`.  Let `H_u = H₀ e^g / Z_g`.  Assume the second moments
`∫ U Uᵀ dν_k` of the tested laws about the common centre have Frobenius norm at most `L₂`, and
`‖U‖² ≤ Θ`.  Then for every `Θ₀`,
`|Cov_{H_u}(U)|_F ≤ (2C₁+2) P` with `P = 2C₁ e^{bΘ₀} L₂ + 2C₁ (4/θ) e^{D - θΘ₀/4}`. -/
theorem tilted_covariance (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ Θ x) {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => U x i * U x j) (positiveWeightMeasure μ (ψ k)))
    (hmoment : ∀ k ∈ t, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (ψ k)) U)) ≤ L₂) (Θ₀ : ℝ) :
    Integrable (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) μ ∧
    (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ) ≤ 2 * C₁ + 1 ∧
    (∀ i j, Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ * (U x i * U x j)) μ) ∧
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) ∧
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U) ≤
      (2 * C₁ + 2) * (2 * C₁ * Real.exp (b * Θ₀) * L₂ +
        2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) := by
  have hC₁ : 1 ≤ C₁ := hdom.one_le_C₁
  have hθ := hmom.θ_pos
  have hbθ : b ≤ θ / 2 := by nlinarith [hmom.one_le_D, hmom.b_nonneg]
  obtain ⟨hZint, hZsub, hZ⟩ := tilted_partition_control hdom hmom hb hsmall h1
  have hZ0 : partition μ (fun y => H₀ y * Complex.exp (g y)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have hHm := measurable_tilted_normalizedDensity hdom hmom
  have hUcoord : ∀ i, Measurable (fun x => U x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  -- second moments in the `ψ`-weighted form of T3's domination control
  have hψsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ := fun k hk i j => by
    have := (integrable_positiveWeightMeasure_iff (μ := μ) (ψ k) _ (hdom.psi_measurable k hk)
      (hdom.psi_nonneg k hk)).mp (hsec k hk i j)
    simpa only [smul_eq_mul] using this
  have hψmom : ∀ k ∈ t, Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) ≤ L₂ :=
    fun k hk => by
      rw [realWeightedSecondMoment_eq_secondMomentMatrix (ψ k) U (hdom.psi_measurable k hk)
        (Filter.Eventually.of_forall (hdom.psi_nonneg k hk))]
      exact hmoment k hk
  obtain ⟨hH0abs, hH0sec, -, hH0mom⟩ := absoluteWeight_domination_control t α ψ H₀ U
    hdom.measurable hUcoord hdom.alpha_nonneg hdom.psi_integral hψsec (C := C₁) (A := 1) (L := L₂)
    (by linarith) zero_le_one hL₂ hdom.alpha_sum hψmom hdom.dom_abs
  -- the two weights of the split
  let w₁ : Ω → ℝ := fun x => (2 * Real.exp (b * Θ₀)) * ‖H₀ x‖
  let T : Ω → ℝ := fun x => if Θ₀ ≤ Θ x then Real.exp (b * Θ x) else 0
  let w₂ : Ω → ℝ := fun x => 2 * ‖H₀ x‖ * T x
  have hTm : Measurable T :=
    Measurable.ite (measurableSet_le measurable_const hmom.Θ_measurable)
      (measurable_const.mul hmom.Θ_measurable).exp measurable_const
  have hT0 : ∀ x, 0 ≤ T x := fun x => by
    by_cases h : Θ₀ ≤ Θ x
    · simp only [T, h, ↓reduceIte]; exact Real.exp_nonneg _
    · simp only [T, h, ↓reduceIte]; exact le_rfl
  have hw₂m : Measurable w₂ := (measurable_const.mul hdom.measurable.norm).mul hTm
  have hw₂0 : ∀ x, 0 ≤ w₂ x := fun x => mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (hT0 x)
  have hTU : ∀ x, T x * ‖U x‖ ^ 2 ≤ weightedExpTail Θ 1 b Θ₀ x := fun x => by
    by_cases h : Θ₀ ≤ Θ x
    · simp only [T, weightedExpTail, h, ↓reduceIte, Real.rpow_one]
      calc Real.exp (b * Θ x) * ‖U x‖ ^ 2 ≤ Real.exp (b * Θ x) * Θ x :=
            mul_le_mul_of_nonneg_left (hUΘ x) (Real.exp_nonneg _)
        _ = Θ x * Real.exp (b * Θ x) := mul_comm _ _
    · simp only [T, weightedExpTail, h, ↓reduceIte, zero_mul]; exact le_rfl
  have hw₂U : ∀ x, |w₂ x| * ‖U x‖ ^ 2 ≤ 2 * (weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖) := fun x => by
    rw [abs_of_nonneg (hw₂0 x)]
    have := mul_le_mul_of_nonneg_left (hTU x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (H₀ x)))
    nlinarith [this]
  obtain ⟨hTint, hTI⟩ := tail_weighted_moment_le hdom hmom Θ₀ hbθ
  have hw₂i : Integrable (fun x => |w₂ x| * ‖U x‖ ^ 2) μ := by
    refine (hTint.const_mul 2).mono' ((continuous_abs.measurable.comp hw₂m).mul (hUm.norm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hw₂U x
  have hw₂sec : ∀ i j, Integrable (fun x => w₂ x * (U x i * U x j)) μ := fun i j =>
    integrable_coordinate_product_of_weighted_norm_sq w₂ U hw₂m hUm hw₂i i j
  have hw₁sec : ∀ i j, Integrable (fun x => w₁ x * (U x i * U x j)) μ := fun i j => by
    have := (hH0sec i j).const_mul (2 * Real.exp (b * Θ₀))
    simpa only [w₁, mul_assoc] using this
  have hsum : ∀ i j, Integrable (fun x => (w₁ x + w₂ x) * (U x i * U x j)) μ := fun i j => by
    simp_rw [add_mul]
    exact (hw₁sec i j).add (hw₂sec i j)
  have hle : ∀ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤ w₁ x + w₂ x := by
    intro x
    have h := norm_tilted_normalizedDensity_le hdom hmom hb hsmall h1 x
    by_cases hx : Θ₀ ≤ Θ x
    · have : w₂ x = 2 * (‖H₀ x‖ * Real.exp (b * Θ x)) := by
        simp only [w₂, T, hx, ↓reduceIte]; ring
      have hw₁0 : 0 ≤ w₁ x := mul_nonneg (by positivity) (norm_nonneg _)
      linarith
    · have hx' : Θ x ≤ Θ₀ := (not_le.mp hx).le
      have : w₂ x = 0 := by simp only [w₂, T, hx, ↓reduceIte, mul_zero]
      have hexp : Real.exp (b * Θ x) ≤ Real.exp (b * Θ₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hmom.b_nonneg)
      have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))
      simp only [w₁]
      nlinarith [this]
  have habs : ∀ i j, Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ * (U x i * U x j)) μ :=
    fun i j => integrable_weighted_coordinate_product_of_le
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖)
      (fun x => w₁ x + w₂ x) U hHm.norm hUcoord
      (Filter.Eventually.of_forall fun x => ⟨norm_nonneg _, hle x⟩) hsum i j
  -- the Frobenius norm of the weighted second moment
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le
    (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖)
    (fun x => w₁ x + w₂ x) U hHm.norm hUcoord hsum
    (Filter.Eventually.of_forall fun x => ⟨norm_nonneg _, hle x⟩)
  have hadd : realWeightedSecondMoment μ (fun x => w₁ x + w₂ x) U =
      fun i j => realWeightedSecondMoment μ w₁ U i j + realWeightedSecondMoment μ w₂ U i j := by
    ext i j
    simp only [realWeightedSecondMoment, add_mul]
    exact integral_add (hw₁sec i j) (hw₂sec i j)
  have hP1 : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ w₁ U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ := by
    have e : realWeightedSecondMoment μ w₁ U =
        fun i j => (2 * Real.exp (b * Θ₀)) * realWeightedSecondMoment μ (fun x => ‖H₀ x‖) U i j :=
      realWeightedSecondMoment_const_mul (2 * Real.exp (b * Θ₀)) (fun x => ‖H₀ x‖) U
    rw [e, sqrt_frobeniusSq_const_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hH0mom (by positivity : 0 ≤ 2 * Real.exp (b * Θ₀))
    nlinarith [this]
  have hP2 : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ w₂ U)) ≤
      2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    refine (sqrt_frobeniusSq_realWeightedSecondMoment_le_integral w₂ U hw₂m hUm hw₂i).trans ?_
    calc
      (∫ x, |w₂ x| * ‖U x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * (weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖) ∂μ :=
        integral_mono hw₂i (hTint.const_mul 2) hw₂U
      _ = 2 * ∫ x, weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖ ∂μ := integral_const_mul _ _
      _ ≤ 2 * (C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) :=
        mul_le_mul_of_nonneg_left hTI (by norm_num)
      _ = _ := by ring
  have hPtot : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    refine hmono.trans ?_
    rw [hadd]
    exact (sqrt_frobeniusSq_add_le _ _).trans (add_le_add hP1 hP2)
  -- mass of `|H_u|`
  obtain ⟨hFint, hFI⟩ := tilt_first_moment_le hdom hmom hb
  have hmajint : Integrable (fun x => 2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖)) μ :=
    (hH0abs.add hFint).const_mul 2
  have hHabs : Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) μ := by
    refine hmajint.mono' hHm.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_tilted_normalizedDensity_le_two hdom hmom hb hsmall h1 x
  have hmass : (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ) ≤
      2 * C₁ + 1 := by
    have h0 := (norm_mass_le hdom).2
    calc
      _ ≤ ∫ x, 2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖) ∂μ :=
        integral_mono hHabs hmajint (norm_tilted_normalizedDensity_le_two hdom hmom hb hsmall h1)
      _ = 2 * ((∫ x, ‖H₀ x‖ ∂μ) + ∫ x, ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖ ∂μ) := by
        rw [integral_const_mul, integral_add hH0abs hFint]
      _ ≤ 2 * (C₁ + 1 / 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h0 (hFI.trans ?_)) (by norm_num)
        nlinarith
      _ = 2 * C₁ + 1 := by ring
  refine ⟨hHabs, hmass, habs, hPtot, ?_⟩
  -- complex covariance
  have hHint : Integrable (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) μ :=
    integrable_normalizedDensity hZint
  have hnorm1 := integral_normalizedDensity hZ0
  have hfirst := integrable_complex_weighted_first_of_second
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord hHabs habs
  have hcov := complexFrobeniusNorm_centered_le
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord habs hHint hfirst hnorm1
  have hmean := complexWeightedMean_sq_le_mass_mul_frobenius
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord hHabs habs
  set Pn := Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) with hPn
  set m := ∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ with hm
  have hPn0 : 0 ≤ Pn := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hP0 : 0 ≤ 2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    have : 0 ≤ C₁ := by linarith
    positivity
  calc
    _ ≤ Pn + m * Pn := hcov.trans (add_le_add le_rfl hmean)
    _ = (1 + m) * Pn := by ring
    _ ≤ (2 * C₁ + 2) * (2 * C₁ * Real.exp (b * Θ₀) * L₂ +
        2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) :=
      mul_le_mul (by linarith) hPtot hPn0 (by linarith)

end Covariance

section Mean

open scoped BigOperators RealInnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace Ω] in
/-- Testing with a real direction: `∑ conj(v_i) ζ_i`-pairing is the real inner product. -/
theorem complexCoordinatePairing_real (v u : EuclideanSpace ℝ ι) :
    complexCoordinatePairing (fun i => (v i : ℂ)) u = ((⟪v, u⟫ : ℝ) : ℂ) := by
  simp only [complexCoordinatePairing, Complex.conj_ofReal, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Directional Cauchy--Schwarz for the weighted mean:
`|∑ v_i E[(H) U_i]|² ≤ ‖H - 1‖²_{L²(μ)} ∫⟨v,U⟩² dμ` when `E_μ U = 0`. -/
theorem complexWeightedMean_pairing_sq_le [IsProbabilityMeasure μ] (H : Ω → ℂ)
    (U : Ω → EuclideanSpace ℝ ι) (hH : MemLp (fun x => H x - 1) 2 μ) (hU : MemLp U 2 μ)
    (hcenter : ∫ x, U x ∂μ = 0) (v : EuclideanSpace ℝ ι) :
    ‖∑ i, (v i : ℂ) * complexWeightedMean μ H U i‖ ^ 2 ≤
      (∫ x, ‖H x - 1‖ ^ 2 ∂μ) * ∫ x, ⟪v, U x⟫ ^ 2 ∂μ := by
  have hHL2 : MemLp H 2 μ := memLp_of_memLp_sub_one hH
  have hf : MemLp (fun x => ⟪v, U x⟫) 2 μ := hU.const_inner v
  have hfC : MemLp (fun x => ((⟪v, U x⟫ : ℝ) : ℂ)) 2 μ := hf.ofReal
  have hfirst : ∀ i, Integrable (fun x => H x * (U x i : ℂ)) μ := fun i => by
    have := integrable_smul_of_memLp_two hHL2 (E := ℂ) (U := fun x => (U x i : ℂ))
      (memLp_real_coordinate U hU i).ofReal
    simpa only [smul_eq_mul] using this
  have hsum : (∑ i, (v i : ℂ) * complexWeightedMean μ H U i) =
      ∫ x, H x * ((⟪v, U x⟫ : ℝ) : ℂ) ∂μ := by
    have h := integral_weighted_complexCoordinatePairing H U (fun i => (v i : ℂ)) hfirst
    simp only [complexCoordinatePairing_real, Complex.conj_ofReal] at h
    exact h.symm
  have hcen : (∫ x, ((⟪v, U x⟫ : ℝ) : ℂ) ∂μ) = 0 := by
    rw [integral_complex_ofReal, integral_inner (hU.integrable (by norm_num)) v, hcenter]
    simp
  have hI1 : Integrable (fun x => (H x - 1) * ((⟪v, U x⟫ : ℝ) : ℂ)) μ := by
    have := integrable_smul_of_memLp_two hH (E := ℂ) hfC
    simpa only [smul_eq_mul] using this
  have hsplit : (∫ x, H x * ((⟪v, U x⟫ : ℝ) : ℂ) ∂μ) =
      ∫ x, (H x - 1) * ((⟪v, U x⟫ : ℝ) : ℂ) ∂μ := by
    have hpt (x : Ω) : H x * ((⟪v, U x⟫ : ℝ) : ℂ) =
        (H x - 1) * ((⟪v, U x⟫ : ℝ) : ℂ) + ((⟪v, U x⟫ : ℝ) : ℂ) := by ring
    simp_rw [hpt]
    rw [integral_add hI1 (hfC.integrable (by norm_num)), hcen, add_zero]
  rw [hsum, hsplit]
  have hCS := integral_norm_smul_le_sqrt hH hfC
  have hnorm_le : ‖∫ x, (H x - 1) * ((⟪v, U x⟫ : ℝ) : ℂ) ∂μ‖ ≤
      Real.sqrt (∫ x, ‖H x - 1‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ⟪v, U x⟫ ^ 2 ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hCS ⊢
    exact hCS
  have ha : 0 ≤ ∫ x, ‖H x - 1‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ ∫ x, ⟪v, U x⟫ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ (Real.sqrt (∫ x, ‖H x - 1‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ⟪v, U x⟫ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

end Mean

section TiltedMean

open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [IsProbabilityMeasure μ]
  (hdom : HullDomination μ t ψ α β C₁ C₂ H₀) (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

/-- Directional (Loewner-type) bounds for the mean offset `E_s[(H_u - 1) U]`:
for every real direction `v`, the modulus, real part and imaginary part of
`∑ v_i E_μ[H_u U_i]` have square at most `(8η₀ + 896 C₂ (bD/θ)²) ∫⟨v,U⟩² dμ`. -/
theorem tilted_mean_loewner (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) {η₀ : ℝ} (hL2 : MemLp (fun x => H₀ x - 1) 2 μ)
    (hη : (∫ x, ‖H₀ x - 1‖ ^ 2 ∂μ) ≤ η₀) (U : Ω → EuclideanSpace ℝ ι) (hU : MemLp U 2 μ)
    (hcenter : ∫ x, U x ∂μ = 0) (v : EuclideanSpace ℝ ι) :
    ‖∑ i, (v i : ℂ) * complexWeightedMean μ
        (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U i‖ ^ 2 ≤
        (8 * η₀ + 896 * C₂ * (b * D / θ) ^ 2) * ∫ x, ⟪v, U x⟫ ^ 2 ∂μ ∧
      (∑ i, v i * (complexWeightedMean μ
        (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U i).re) ^ 2 ≤
        (8 * η₀ + 896 * C₂ * (b * D / θ) ^ 2) * ∫ x, ⟪v, U x⟫ ^ 2 ∂μ ∧
      (∑ i, v i * (complexWeightedMean μ
        (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U i).im) ^ 2 ≤
        (8 * η₀ + 896 * C₂ * (b * D / θ) ^ 2) * ∫ x, ⟪v, U x⟫ ^ 2 ∂μ := by
  obtain ⟨hHL2, hHI⟩ := tilted_normalizedDensity_L2 hdom hmom hb hsmall h1 hL2 hη
  have hf : 0 ≤ ∫ x, ⟪v, U x⟫ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hmain := (complexWeightedMean_pairing_sq_le
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHL2 hU hcenter v).trans
    (mul_le_mul_of_nonneg_right hHI hf)
  refine ⟨hmain, ?_, ?_⟩
  · refine le_trans ?_ hmain
    have h := Complex.abs_re_le_norm (∑ i, (v i : ℂ) * complexWeightedMean μ
        (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U i)
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this
    simpa [Complex.re_sum] using this
  · refine le_trans ?_ hmain
    have h := Complex.abs_im_le_norm (∑ i, (v i : ℂ) * complexWeightedMean μ
        (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U i)
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this
    simpa [Complex.im_sum] using this

end TiltedMean

section ExplicitCovariance

open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
  (hdom : HullDomination μ t ψ α β C₁ C₂ H₀) (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

/-- Covariance bound with the threshold `Θ₀ = (4/θ)(D + log(8C₁/θ))` chosen explicitly:
`|Cov_{H_u}(U)|_F ≤ (2C₁+2)((32/15) C₁ + 1) L₂` for `L₂ ≥ 1`, `θ ≤ 1`,
`64 b (D + log(8C₁/θ)) ≤ θ`. -/
theorem tilted_covariance_explicit (hθ1 : θ ≤ 1)
    (hlog : 64 * b * (D + Real.log (8 * C₁ / θ)) ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ Θ x)
    {L₂ : ℝ} (hL₂ : 1 ≤ L₂)
    (hsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => U x i * U x j) (positiveWeightMeasure μ (ψ k)))
    (hmoment : ∀ k ∈ t, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (ψ k)) U)) ≤ L₂) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U) ≤
      (2 * C₁ + 2) * ((32 / 15) * C₁ + 1) * L₂ := by
  have hC₁ := hdom.one_le_C₁
  have hθ := hmom.θ_pos
  have hD := hmom.one_le_D
  have hb0 := hmom.b_nonneg
  have h8 : 1 ≤ 8 * C₁ / θ := by
    rw [le_div_iff₀ hθ]; nlinarith
  have hlog0 : 0 ≤ Real.log (8 * C₁ / θ) := Real.log_nonneg h8
  have hb : 8 * b * D ≤ θ := by nlinarith
  set Θ₀ : ℝ := 4 / θ * (D + Real.log (8 * C₁ / θ)) with hΘ₀
  have hbΘ₀ : b * Θ₀ ≤ 1 / 16 := by
    have : b * Θ₀ = 4 * (b * (D + Real.log (8 * C₁ / θ))) / θ := by rw [hΘ₀]; field_simp
    rw [this, div_le_iff₀ hθ]
    nlinarith
  have hexp : Real.exp (b * Θ₀) ≤ 16 / 15 := by
    refine (Real.exp_bound_div_one_sub_of_interval (mul_nonneg hb0 (by positivity)) (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have htail : Real.exp (D - θ / 4 * Θ₀) = θ / (8 * C₁) := by
    have : D - θ / 4 * Θ₀ = -Real.log (8 * C₁ / θ) := by
      rw [hΘ₀]; field_simp; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  obtain ⟨-, -, -, -, hcov⟩ := tilted_covariance hdom hmom hb hsmall h1 U hUm hUΘ
    (L₂ := L₂) (by linarith) hsec hmoment Θ₀
  refine hcov.trans ?_
  have hP : 2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) ≤
      ((32 / 15) * C₁ + 1) * L₂ := by
    rw [htail]
    have e : 2 * C₁ * (4 / θ * (θ / (8 * C₁))) = 1 := by field_simp; norm_num
    rw [e]
    have : 2 * C₁ * Real.exp (b * Θ₀) * L₂ ≤ 2 * C₁ * (16 / 15) * L₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by linarith)) (by linarith)
    nlinarith
  calc
    _ ≤ (2 * C₁ + 2) * (((32 / 15) * C₁ + 1) * L₂) :=
      mul_le_mul_of_nonneg_left hP (by linarith)
    _ = _ := by ring

end ExplicitCovariance

end SqrtDiffusion.Posterior
