import DiffusionLower.Backup.ForwardMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fractional exponential moments of the actual forward posterior means

Source: the fractional-power Jensen step in CCDR26 Appendix F.
The exact actual-law statement was independently reviewed by `backup_reuse`
and released by the coordinator on 2026-10-17; see the source contract Section 10.
The full exponential-moment bound is proved in `ForwardMoment`, not assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace DiffusionLower.Backup

variable {d : ℕ}

instance forwardPairLaw_probability (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) : IsProbabilityMeasure (forwardPairLaw π t delta) := by
  unfold forwardPairLaw
  infer_instance

def forwardScaledMeanExp (π : Measure (Euc d)) (t delta theta : ℝ)
    (p : Euc d × Euc d) : ℝ :=
  Real.exp (theta*(‖Dense.PhysicalChannel.posteriorMean π t p.1-
    Dense.PhysicalChannel.posteriorMean π (t+delta) p.2‖^2/(32*(t+delta))))

theorem forwardScaledMeanExp_eq_rpow (π : Measure (Euc d)) (t delta theta : ℝ)
    (p : Euc d × Euc d) :
    forwardScaledMeanExp π t delta theta p = forwardMeanExp π t delta p ^ theta := by
  unfold forwardScaledMeanExp forwardMeanExp
  rw [← Real.exp_mul]
  congr 1
  ring

/-- The intrinsic exponent retains the full fractional-power improvement. -/
theorem forward_scaled_mean_exp_integrable_and_bound (π : Measure (Euc d))
    [IsProbabilityMeasure π] {t delta theta : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hθ₀ : 0 ≤ theta) (hθ₁ : theta ≤ 1) :
    Integrable (forwardScaledMeanExp π t delta theta) (forwardPairLaw π t delta) ∧
    (∫ p, forwardScaledMeanExp π t delta theta p ∂forwardPairLaw π t delta) ≤
      Real.exp (16*theta*SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support) := by
  obtain ⟨hi,hb⟩ := forward_mean_exp_integrable_and_bound π ht hd
  have hm := (Real.continuous_rpow_const hθ₀).measurable.comp
    (measurable_forwardMeanExp π t delta)
  have hpoint (p : Euc d × Euc d) : 1 ≤ forwardMeanExp π t delta p := by
    unfold forwardMeanExp
    apply Real.one_le_exp_iff.mpr
    positivity
  have hiθ : Integrable (fun p => forwardMeanExp π t delta p ^ theta)
      (forwardPairLaw π t delta) := by
    refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hpoint p)) _)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hpoint p) hθ₁
  have hj := (Real.concaveOn_rpow hθ₀ hθ₁).le_map_integral
    (Real.continuous_rpow_const hθ₀).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun p => le_trans zero_le_one (hpoint p)) hi hiθ
  have he : forwardScaledMeanExp π t delta theta =
      fun p => forwardMeanExp π t delta p ^ theta := by
    funext p
    exact forwardScaledMeanExp_eq_rpow π t delta theta p
  rw [he]
  refine ⟨hiθ, hj.trans ?_⟩
  have hr := Real.rpow_le_rpow
    (integral_nonneg fun p => le_trans zero_le_one (hpoint p)) hb hθ₀
  rw [← Real.exp_mul] at hr
  convert hr using 1
  congr 1
  ring

end DiffusionLower.Backup
