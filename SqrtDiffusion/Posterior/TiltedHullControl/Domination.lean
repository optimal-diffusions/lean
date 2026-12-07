import SqrtDiffusion.Posterior.PositiveSecondMoment

/-!
# Domination of an interpolation likelihood by tested laws

`lem:posterior-interpolation`(b) dominates `|H_0| ν_0` and `|H_0|² ν_0` by
positive combinations of the tested laws.  `HullDomination` records this in the
pointwise form proved by T3 (`normalized_interpolationWeight_domination`): a
finite family of probability densities `ψ_k` relative to the base law `μ` (so the
tested laws are `ν_k = ψ_k μ`), with weights of total mass at most one.  It is a
hypothesis about `H_0` alone.  The transfer lemmas turn integrals against
`|H_0|` and `|H_0|²` into integrals against the tested laws.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

variable {Ω κ : Type*} [MeasurableSpace Ω]

/-- Pointwise domination of `|H₀|` and `|H₀|²` by mixtures of the densities `ψ_k` of the
tested laws `ν_k = positiveWeightMeasure μ (ψ k)`. -/
structure HullDomination (μ : Measure Ω) (t : Finset κ) (ψ : κ → Ω → ℝ) (α β : κ → ℝ)
    (C₁ C₂ : ℝ) (H₀ : Ω → ℂ) : Prop where
  measurable : Measurable H₀
  psi_measurable : ∀ k ∈ t, Measurable (ψ k)
  psi_nonneg : ∀ k ∈ t, ∀ x, 0 ≤ ψ k x
  psi_integral : ∀ k ∈ t, ∫ x, ψ k x ∂μ = 1
  alpha_nonneg : ∀ k ∈ t, 0 ≤ α k
  beta_nonneg : ∀ k ∈ t, 0 ≤ β k
  alpha_sum : ∑ k ∈ t, α k ≤ 1
  beta_sum : ∑ k ∈ t, β k ≤ 1
  one_le_C₁ : 1 ≤ C₁
  C₂_nonneg : 0 ≤ C₂
  dom_abs : ∀ᵐ x ∂μ, ‖H₀ x‖ ≤ C₁ * ∑ k ∈ t, α k * ψ k x
  dom_sq : ∀ᵐ x ∂μ, ‖H₀ x‖ ^ 2 ≤ C₂ * ∑ k ∈ t, β k * ψ k x

variable {μ : Measure Ω} {t : Finset κ} {ψ : κ → Ω → ℝ} {α β : κ → ℝ} {C₁ C₂ : ℝ}
  {H₀ : Ω → ℂ}

/-- Integrability against the tested law `ψ μ` is integrability of `ψ • V` against `μ`. -/
theorem integrable_positiveWeightMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : Ω → ℝ) (V : Ω → E) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) :
    Integrable V (positiveWeightMeasure μ r) ↔ Integrable (fun x => r x • V x) μ := by
  rw [positiveWeightMeasure, integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hr0 x)]

/-- A tested density is integrable (its integral is one). -/
theorem HullDomination.integrable_psi (h : HullDomination μ t ψ α β C₁ C₂ H₀) {k : κ}
    (hk : k ∈ t) : Integrable (ψ k) μ := by
  apply Integrable.of_integral_ne_zero
  rw [h.psi_integral k hk]
  norm_num

/-- The tested law `ψ_k μ` is a probability measure. -/
theorem HullDomination.isProbabilityMeasure_testedLaw
    (h : HullDomination μ t ψ α β C₁ C₂ H₀) {k : κ} (hk : k ∈ t) :
    IsProbabilityMeasure (positiveWeightMeasure μ (ψ k)) :=
  isProbabilityMeasure_positiveWeightMeasure (ψ k) (h.integrable_psi hk)
    (Filter.Eventually.of_forall (h.psi_nonneg k hk)) (h.psi_integral k hk)

/-- Change of measure for a nonnegative weight on a tested law. -/
theorem HullDomination.integral_psi_mul (h : HullDomination μ t ψ α β C₁ C₂ H₀) {k : κ}
    (hk : k ∈ t) (F : Ω → ℝ) :
    (∫ x, ψ k x * F x ∂μ) = ∫ x, F x ∂positiveWeightMeasure μ (ψ k) := by
  rw [integral_positiveWeightMeasure_eq_weighted (ψ k) F (h.psi_measurable k hk)
    (Filter.Eventually.of_forall (h.psi_nonneg k hk))]
  rfl

/-- Transfer for `|H₀|`: integrals of `F |H₀|` are controlled by `C₁ B` when `∫ F dν_k ≤ B`. -/
theorem HullDomination.integral_mul_norm_le (h : HullDomination μ t ψ α β C₁ C₂ H₀)
    {F : Ω → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (hFint : ∀ k ∈ t, Integrable F (positiveWeightMeasure μ (ψ k)))
    (hFB : ∀ k ∈ t, (∫ x, F x ∂positiveWeightMeasure μ (ψ k)) ≤ B) :
    Integrable (fun x => F x * ‖H₀ x‖) μ ∧ (∫ x, F x * ‖H₀ x‖ ∂μ) ≤ C₁ * B := by
  have hψF (k : κ) (hk : k ∈ t) : Integrable (fun x => ψ k x * F x) μ := by
    have := (integrable_positiveWeightMeasure_iff (μ := μ) (ψ k) F (h.psi_measurable k hk)
      (h.psi_nonneg k hk)).mp (hFint k hk)
    simpa only [smul_eq_mul] using this
  have hG : Integrable (fun x => C₁ * ∑ k ∈ t, α k * (ψ k x * F x)) μ :=
    (integrable_finsetSum t (fun k hk => (hψF k hk).const_mul (α k))).const_mul C₁
  have hle : ∀ᵐ x ∂μ, F x * ‖H₀ x‖ ≤ C₁ * ∑ k ∈ t, α k * (ψ k x * F x) := by
    filter_upwards [h.dom_abs] with x hx
    have e : C₁ * ∑ k ∈ t, α k * (ψ k x * F x) = F x * (C₁ * ∑ k ∈ t, α k * ψ k x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hx (hF0 x)
  have hint : Integrable (fun x => F x * ‖H₀ x‖) μ := by
    refine hG.mono' (hFm.mul h.measurable.norm).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hF0 x) (norm_nonneg _))]
    exact hx
  refine ⟨hint, ?_⟩
  refine (integral_mono_ae hint hG hle).trans ?_
  rw [integral_const_mul, integral_finsetSum t (fun k hk => (hψF k hk).const_mul (α k))]
  simp only [integral_const_mul]
  have hk : ∀ k ∈ t, α k * (∫ x, ψ k x * F x ∂μ) ≤ α k * B := fun k hk => by
    rw [h.integral_psi_mul hk F]
    exact mul_le_mul_of_nonneg_left (hFB k hk) (h.alpha_nonneg k hk)
  have hsum := Finset.sum_le_sum hk
  rw [← Finset.sum_mul] at hsum
  have hC : 0 ≤ C₁ := by linarith [h.one_le_C₁]
  refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hC
  exact mul_le_of_le_one_left hB h.alpha_sum

/-- Transfer for `|H₀|²`: integrals of `F |H₀|²` are controlled by `C₂ B`. -/
theorem HullDomination.integral_mul_norm_sq_le (h : HullDomination μ t ψ α β C₁ C₂ H₀)
    {F : Ω → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (hFint : ∀ k ∈ t, Integrable F (positiveWeightMeasure μ (ψ k)))
    (hFB : ∀ k ∈ t, (∫ x, F x ∂positiveWeightMeasure μ (ψ k)) ≤ B) :
    Integrable (fun x => F x * ‖H₀ x‖ ^ 2) μ ∧ (∫ x, F x * ‖H₀ x‖ ^ 2 ∂μ) ≤ C₂ * B := by
  have hψF (k : κ) (hk : k ∈ t) : Integrable (fun x => ψ k x * F x) μ := by
    have := (integrable_positiveWeightMeasure_iff (μ := μ) (ψ k) F (h.psi_measurable k hk)
      (h.psi_nonneg k hk)).mp (hFint k hk)
    simpa only [smul_eq_mul] using this
  have hG : Integrable (fun x => C₂ * ∑ k ∈ t, β k * (ψ k x * F x)) μ :=
    (integrable_finsetSum t (fun k hk => (hψF k hk).const_mul (β k))).const_mul C₂
  have hle : ∀ᵐ x ∂μ, F x * ‖H₀ x‖ ^ 2 ≤ C₂ * ∑ k ∈ t, β k * (ψ k x * F x) := by
    filter_upwards [h.dom_sq] with x hx
    have e : C₂ * ∑ k ∈ t, β k * (ψ k x * F x) = F x * (C₂ * ∑ k ∈ t, β k * ψ k x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hx (hF0 x)
  have hint : Integrable (fun x => F x * ‖H₀ x‖ ^ 2) μ := by
    refine hG.mono' (hFm.mul (h.measurable.norm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hF0 x) (sq_nonneg _))]
    exact hx
  refine ⟨hint, ?_⟩
  refine (integral_mono_ae hint hG hle).trans ?_
  rw [integral_const_mul, integral_finsetSum t (fun k hk => (hψF k hk).const_mul (β k))]
  simp only [integral_const_mul]
  have hk : ∀ k ∈ t, β k * (∫ x, ψ k x * F x ∂μ) ≤ β k * B := fun k hk => by
    rw [h.integral_psi_mul hk F]
    exact mul_le_mul_of_nonneg_left (hFB k hk) (h.beta_nonneg k hk)
  have hsum := Finset.sum_le_sum hk
  rw [← Finset.sum_mul] at hsum
  refine mul_le_mul_of_nonneg_left (hsum.trans ?_) h.C₂_nonneg
  exact mul_le_of_le_one_left hB h.beta_sum

end SqrtDiffusion.Posterior
