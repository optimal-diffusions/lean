import SqrtDiffusion.Posterior.AbsoluteTiltCovariance

/-! # Absolute-only relative tilted covariance at every positive scale

The explicit tail cutoff retains the scale instead of using `1 ≤ S`.
Adapted from TiltedHullControl.PositiveScale with the already proved absolute-only split. No square-density domination is assumed or constructed. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} {t : Finset κ} {ψ : κ → Ω → ℝ} {α : κ → ℝ}
  {C₁ : ℝ} {H₀ : Ω → ℂ} {Θ : Ω → ℝ} {g : Ω → ℂ} {b θ D : ℝ}
  (hdom : AbsoluteHullDomination μ t ψ α C₁ H₀)
  (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

/-- A positive tail allowance `e ≤ min(1,S)` preserves the relative covariance constant. -/
theorem absolute_tilted_covariance_explicit_floor {S e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (heS : e ≤ S)
    (hθ1 : θ ≤ 1) (hlog : 64 * b * (D + Real.log (8 * C₁ / (θ * e))) ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ Θ x)
    (hsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => U x i * U x j)
      (positiveWeightMeasure μ (ψ k)))
    (hmoment : ∀ k ∈ t, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (ψ k)) U)) ≤ S) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U) ≤
      (2 * C₁ + 2) * ((32 / 15) * C₁ + 1) * S := by
  have hC := hdom.one_le_C₁
  have hθ := hmom.θ_pos
  have hD := hmom.one_le_D
  have hb0 := hmom.b_nonneg
  have hS : 0 ≤ S := he.le.trans heS
  have h8 : 1 ≤ 8 * C₁ / (θ * e) := by
    rw [le_div_iff₀ (mul_pos hθ he)]
    have hprod : θ * e ≤ 1 := calc
      θ * e ≤ θ * 1 := mul_le_mul_of_nonneg_left he1 hθ.le
      _ ≤ 1 := by simpa using hθ1
    nlinarith
  have hlog0 : 0 ≤ Real.log (8 * C₁ / (θ * e)) := Real.log_nonneg h8
  have hb : 8 * b * D ≤ θ := by nlinarith
  let T : ℝ := 4 / θ * (D + Real.log (8 * C₁ / (θ * e)))
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hbT : b * T ≤ 1 / 16 := by
    have h : b * T = 4 * (b * (D + Real.log (8 * C₁ / (θ * e)))) / θ := by
      dsimp [T]; field_simp
    rw [h, div_le_iff₀ hθ]
    nlinarith
  have hexp : Real.exp (b * T) ≤ 16 / 15 := by
    refine (Real.exp_bound_div_one_sub_of_interval (mul_nonneg hb0 hT0) (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have htail : Real.exp (D - θ / 4 * T) = θ * e / (8 * C₁) := by
    have h : D - θ / 4 * T = -Real.log (8 * C₁ / (θ * e)) := by
      dsimp [T]; field_simp; ring
    rw [h, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  obtain ⟨-, -, -, -, hcov⟩ := absolute_tilted_covariance hdom hmom hb hsmall h1 U hUm hUΘ
    hS hsec hmoment T
  refine hcov.trans ?_
  have hP : 2 * C₁ * Real.exp (b * T) * S +
      2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * T)) ≤ ((32 / 15) * C₁ + 1) * S := by
    rw [htail]
    have hc0 : C₁ ≠ 0 := by linarith
    have etail : 2 * C₁ * (4 / θ * (θ * e / (8 * C₁))) = e := by
      field_simp; ring
    rw [etail]
    have hm : 2 * C₁ * Real.exp (b * T) * S ≤ 2 * C₁ * (16 / 15) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by linarith)) hS
    nlinarith
  exact (mul_le_mul_of_nonneg_left hP (by linarith)).trans_eq (by ring)

/-- The canonical floor is positive for every `S > 0`, including `S < 1`. -/
theorem absolute_tilted_covariance_explicit_positive {S : ℝ} (hS : 0 < S)
    (hθ1 : θ ≤ 1)
    (hlog : 64 * b * (D + Real.log (8 * C₁ / (θ * min 1 S))) ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ Θ x)
    (hsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => U x i * U x j)
      (positiveWeightMeasure μ (ψ k)))
    (hmoment : ∀ k ∈ t, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (ψ k)) U)) ≤ S) :
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U) ≤
      (2 * C₁ + 2) * ((32 / 15) * C₁ + 1) * S :=
  absolute_tilted_covariance_explicit_floor hdom hmom (lt_min (by norm_num) hS)
    (min_le_left _ _) (min_le_right _ _) hθ1 hlog hsmall h1 U hUm hUΘ hsec hmoment
end SqrtDiffusion.Posterior
