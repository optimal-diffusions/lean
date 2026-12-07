import SqrtDiffusion.Probability.Hellinger
import SqrtDiffusion.Probability.HellingerBregman

/-!
# Absolutely continuous likelihood estimates

These are the dominated-phase estimates for adaptive comparison. The target
sequential theorem still requires a separate singular-law regularization step.
-/

open MeasureTheory

namespace SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

@[fun_prop]
theorem measurable_triangularDiscrim : Measurable triangularDiscrim := by
  unfold triangularDiscrim
  fun_prop

theorem integrable_triangularDiscrim (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ triangularDiscrim (f x)) μ := by
  apply (hf.add (integrable_const 1)).mono'
    (measurable_triangularDiscrim.comp hm).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ by
    change ‖triangularDiscrim (f x)‖ ≤ f x + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (triangularDiscrim_nonneg _ (hn x))]
    exact triangularDiscrim_le_add_one _ (hn x)

theorem integrable_toReal_rnDeriv (P Q : Measure Ω) [IsFiniteMeasure Q] :
    Integrable (fun x ↦ (Q.rnDeriv P x).toReal) P := by
  simpa only [sqrtDensity_sq] using (memLp_sqrtDensity Q P).integrable_sq

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem squaredHellinger_eq_integral_rnDeriv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    squaredHellinger P Q =
      ∫ x, (Real.sqrt ((Q.rnDeriv P x).toReal) - 1) ^ 2 ∂P := by
  rw [squaredHellinger_comm P Q,
    squaredHellinger_eq_integral Q P P hQP Measure.AbsolutelyContinuous.rfl]
  apply integral_congr_ae
  filter_upwards [P.rnDeriv_self] with x hx
  simp [sqrtDensity, hx]

/-- The triangular potential dominates Hellinger in the absolutely continuous phase. -/
theorem squaredHellinger_le_integral_triangularDiscrim (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    squaredHellinger P Q ≤ ∫ x, triangularDiscrim ((Q.rnDeriv P x).toReal) ∂P := by
  rw [squaredHellinger_eq_integral_rnDeriv P Q hQP]
  have hsq : Integrable (fun x ↦ (Real.sqrt ((Q.rnDeriv P x).toReal) - 1) ^ 2) P :=
    ((memLp_sqrtDensity Q P).sub (memLp_const 1)).integrable_sq
  apply integral_mono hsq
    (integrable_triangularDiscrim P _ (integrable_toReal_rnDeriv P Q)
      (Q.measurable_rnDeriv P).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg))
  intro x
  exact sqrt_sub_one_sq_le_triangularDiscrim _ ENNReal.toReal_nonneg

/-- The Bregman linear term cancels because a probability likelihood has mean one. -/
theorem integral_triangularDiscrim_mul_rnDeriv_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    (∫ x, triangularDiscrim (θ * (Q.rnDeriv P x).toReal) ∂P) ≤
      triangularDiscrim θ + 4 * squaredHellinger P Q := by
  let t := fun x ↦ (Q.rnDeriv P x).toReal
  have ht : Integrable t P := integrable_toReal_rnDeriv P Q
  have hm : Measurable t := (Q.measurable_rnDeriv P).ennreal_toReal
  have hft := integrable_triangularDiscrim P _ (ht.const_mul θ) (hm.const_mul θ)
    (fun x ↦ mul_nonneg hθ ENNReal.toReal_nonneg)
  have hlin : Integrable (fun x ↦ θ * triangularDiscrimDeriv θ * (t x - 1)) P :=
    (ht.sub (integrable_const 1)).const_mul _
  have hsq : Integrable (fun x ↦ (Real.sqrt (t x) - 1) ^ 2) P :=
    ((memLp_sqrtDensity Q P).sub (memLp_const 1)).integrable_sq
  have hmean : ∫ x, t x ∂P = 1 := by
    simpa [t] using Measure.integral_toReal_rnDeriv hQP
  have hcancel : (∫ x, θ * triangularDiscrimDeriv θ * (t x - 1) ∂P) = 0 := by
    rw [integral_const_mul, integral_sub ht (integrable_const 1), hmean]
    simp
  have hbound : (∫ x, triangularDiscrim (θ * t x) - triangularDiscrim θ -
      θ * triangularDiscrimDeriv θ * (t x - 1) ∂P) ≤
      ∫ x, 4 * (Real.sqrt (t x) - 1) ^ 2 ∂P := by
    apply integral_mono ((hft.sub (integrable_const _)).sub hlin) (hsq.const_mul 4)
    intro x
    exact triangularDiscrim_bregman_le θ (t x) hθ ENNReal.toReal_nonneg
  have hfc : Integrable (fun x ↦ triangularDiscrim (θ * t x) - triangularDiscrim θ) P :=
    hft.sub (integrable_const _)
  rw [integral_sub hfc hlin,
    integral_sub hft (integrable_const (triangularDiscrim θ)), hcancel, integral_const_mul,
    ← squaredHellinger_eq_integral_rnDeriv P Q hQP] at hbound
  have hh :
    (∫ x, triangularDiscrim (θ * t x) ∂P) - triangularDiscrim θ ≤
      4 * squaredHellinger P Q := by simpa using hbound
  change (∫ x, triangularDiscrim (θ * t x) ∂P) ≤ _
  linarith

end SqrtDiffusion
