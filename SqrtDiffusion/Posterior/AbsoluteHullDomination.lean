import SqrtDiffusion.Posterior.TiltedHullControl.Domination

/-! # The absolute-mixture hypotheses actually needed for first-order tilt control
This separates the proved absolute domination from the stronger, independent
square-density domination. The change-of-measure proofs are adapted from the
existing TiltedHullControl.Domination module; no historical source is changed. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω κ : Type*} [MeasurableSpace Ω]

/-- Only absolute-density domination is asserted; there is no square-density field. -/
structure AbsoluteHullDomination (μ : Measure Ω) (t : Finset κ) (ψ : κ → Ω → ℝ)
    (α : κ → ℝ) (C₁ : ℝ) (H₀ : Ω → ℂ) : Prop where
  measurable : Measurable H₀
  psi_measurable : ∀ k ∈ t, Measurable (ψ k)
  psi_nonneg : ∀ k ∈ t, ∀ x, 0≤ψ k x
  psi_integral : ∀ k ∈ t, ∫ x, ψ k x ∂μ=1
  alpha_nonneg : ∀ k ∈ t, 0≤α k
  alpha_sum : ∑ k ∈ t, α k≤1
  one_le_C₁ : 1≤C₁
  dom_abs : ∀ᵐ x ∂μ, ‖H₀ x‖≤C₁*∑ k ∈ t, α k*ψ k x

/-- Existing stronger certificates imply exactly the weaker absolute certificate. -/
theorem HullDomination.toAbsolute {μ : Measure Ω} {t : Finset κ} {ψ : κ → Ω → ℝ}
    {α β : κ → ℝ} {C₁ C₂ : ℝ} {H₀ : Ω → ℂ}
    (h : HullDomination μ t ψ α β C₁ C₂ H₀) : AbsoluteHullDomination μ t ψ α C₁ H₀ :=
  ⟨h.measurable,h.psi_measurable,h.psi_nonneg,h.psi_integral,h.alpha_nonneg,
    h.alpha_sum,h.one_le_C₁,h.dom_abs⟩

variable {μ : Measure Ω} {t : Finset κ} {ψ : κ → Ω → ℝ} {α : κ → ℝ}
  {C₁ : ℝ} {H₀ : Ω → ℂ}

theorem AbsoluteHullDomination.integrable_psi (h : AbsoluteHullDomination μ t ψ α C₁ H₀) {k : κ}
    (hk : k ∈ t) : Integrable (ψ k) μ := by
  apply Integrable.of_integral_ne_zero
  rw [h.psi_integral k hk]
  norm_num

/-- The tested law `ψ_k μ` is a probability measure. -/
theorem AbsoluteHullDomination.isProbabilityMeasure_testedLaw
    (h : AbsoluteHullDomination μ t ψ α C₁ H₀) {k : κ} (hk : k ∈ t) :
    IsProbabilityMeasure (positiveWeightMeasure μ (ψ k)) :=
  isProbabilityMeasure_positiveWeightMeasure (ψ k) (h.integrable_psi hk)
    (Filter.Eventually.of_forall (h.psi_nonneg k hk)) (h.psi_integral k hk)

/-- Change of measure for a nonnegative weight on a tested law. -/
theorem AbsoluteHullDomination.integral_psi_mul (h : AbsoluteHullDomination μ t ψ α C₁ H₀) {k : κ}
    (hk : k ∈ t) (F : Ω → ℝ) :
    (∫ x, ψ k x * F x ∂μ) = ∫ x, F x ∂positiveWeightMeasure μ (ψ k) := by
  rw [integral_positiveWeightMeasure_eq_weighted (ψ k) F (h.psi_measurable k hk)
    (Filter.Eventually.of_forall (h.psi_nonneg k hk))]
  rfl

/-- Transfer for `|H₀|`: integrals of `F |H₀|` are controlled by `C₁ B` when `∫ F dν_k ≤ B`. -/
theorem AbsoluteHullDomination.integral_mul_norm_le (h : AbsoluteHullDomination μ t ψ α C₁ H₀)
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


end SqrtDiffusion.Posterior
