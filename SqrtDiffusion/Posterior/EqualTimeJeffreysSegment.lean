import SqrtDiffusion.Tests.EqualTimeJeffreys
import SqrtDiffusion.Channel.CovarianceThirdMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact equal-time Jeffreys divergence along the actual affine segment

Finiteness precedes the real identity. The genuine covariance derivative
supplies continuity, integrability and scalar FTC, including singular covariance.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Actual equal-time divergence is finite before taking its real value. -/
theorem jeffreys_segment_ne_top (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u (x+Δ)) ≠ ∞ :=
  Tests.jeffreys_equalTime_ne_top prior u x (x+Δ)

theorem continuous_covariance_segment_quadratic (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    Continuous (fun θ : ℝ => ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫) := by
  have hC : Continuous (Channel.posteriorCovariance prior u) :=
    continuous_iff_continuousAt.mpr fun z =>
      (Channel.hasFDerivAt_posteriorCovariance_centered prior hprior u z).continuousAt
  exact (innerSL ℝ Δ).continuous.comp
    ((hC.comp (by fun_prop : Continuous (fun θ : ℝ => x+θ • Δ))).clm_apply continuous_const)

theorem intervalIntegrable_covariance_segment_quadratic (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    IntervalIntegrable (fun θ : ℝ => ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫)
      volume 0 1 :=
  (continuous_covariance_segment_quadratic prior hprior u x Δ).intervalIntegrable 0 1

/-- Positive semidefiniteness is used without dividing by a covariance eigenvalue. -/
theorem covariance_segment_quadratic_nonneg (u : ℝ) (x Δ : EuclideanSpace ℝ ι) (θ : ℝ) :
    0 ≤ ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫ := by
  rw [real_inner_comm]
  exact Channel.posteriorCovariance_nonneg prior u (x+θ • Δ) Δ

/-- Exact scalar FTC for the actual covariance along the whole segment. -/
theorem toReal_jeffreys_segment_eq_intervalIntegral (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u (x+Δ))).toReal =
      ∫ θ in (0:ℝ)..1, ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫ := by
  let f : ℝ → ℝ := fun θ => ⟪Δ,Channel.posteriorMean prior u (x+θ • Δ)⟫
  have hf (θ : ℝ) : HasDerivAt f ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫ θ := by
    have hpath : HasDerivAt (fun t : ℝ => x+t • Δ) Δ θ := by
      convert (hasDerivAt_const θ x).add ((hasDerivAt_id θ).smul_const Δ) using 1
      · rfl
      · simp only [zero_add,one_smul]
    exact (innerSL ℝ Δ).hasFDerivAt.comp_hasDerivAt θ
      ((Channel.hasFDerivAt_posteriorMean prior hprior u _).comp_hasDerivAt θ hpath)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hf θ)
    (intervalIntegrable_covariance_segment_quadratic prior hprior u x Δ)
  calc
    _ = ⟪Δ,Channel.posteriorMean prior u (x+Δ)-Channel.posteriorMean prior u x⟫ := by
      rw [Tests.toReal_jeffreys_equalTime]
      simp only [inner_sub_left,inner_sub_right,inner_add_left]
      ring
    _ = _ := by simpa only [f,zero_smul,one_smul,add_zero,inner_sub_right] using hFTC.symm

/-- Genuine nonnegative set-integral form on the closed unit segment. -/
theorem toReal_jeffreys_segment_eq_setIntegral (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    (jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u (x+Δ))).toReal =
      ∫ θ in Set.Icc (0:ℝ) 1, ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫ := by
  rw [toReal_jeffreys_segment_eq_intervalIntegral prior hprior,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Icc_eq_integral_Ioc]

theorem integrableOn_covariance_segment_quadratic (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    IntegrableOn (fun θ : ℝ => ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫)
      (Set.Icc (0:ℝ) 1) :=
  (continuous_covariance_segment_quadratic prior hprior u x Δ).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The actual extended divergence equals a genuine nonnegative integral. -/
theorem jeffreys_segment_eq_lintegral (hprior : MemLp id 2 prior)
    (u : ℝ) (x Δ : EuclideanSpace ℝ ι) :
    jeffreysDiv (Channel.posterior prior u x) (Channel.posterior prior u (x+Δ)) =
      ∫⁻ θ in Set.Icc (0:ℝ) 1,
        ENNReal.ofReal ⟪Δ,Channel.posteriorCovariance prior u (x+θ • Δ) Δ⟫ := by
  rw [← ENNReal.ofReal_toReal (jeffreys_segment_ne_top prior u x Δ),
    toReal_jeffreys_segment_eq_setIntegral prior hprior]
  exact ofReal_integral_eq_lintegral_ofReal
    (integrableOn_covariance_segment_quadratic prior hprior u x Δ)
    (Filter.Eventually.of_forall (covariance_segment_quadratic_nonneg prior u x Δ))

end SqrtDiffusion.Posterior
