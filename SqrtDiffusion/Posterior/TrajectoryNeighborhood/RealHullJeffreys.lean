import SqrtDiffusion.Posterior.RealTiltedInterpolationJeffreys
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveTested

/-! # Actual posterior Jeffreys control from a real natural-parameter hull

The source finite exponential-family identity is converted to the actual
normalized tilt. Gaussian posterior integrability supplies every needed log
and centered statistic, with no prior-moment assumption.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

/-- Adding a real constant to an integrable exponential does not change its tilted law. -/
theorem real_tilt_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (he : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    μ.tilted (fun x => f x+c) = μ.tilted f := by
  let := isProbabilityMeasure_tilted he
  have h := tilted_tilted he (fun _ => c)
  rw [tilted_const] at h
  exact h.symm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
variable {L D Q δ : ℝ}

/-- Finite real posterior hull plus the centered Euler-offset tilt, with actual normalization. -/
theorem posterior_real_hull_jeffreys_le
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    (a : κ → ℝ) (ha : ∀ i, 0≤a i) (hcap : ∑ i, a i≤3/8) (c : ℝ)
    (hc : 64*|c| *positiveTrajectoryBudget L D Q δ≤1/80)
    (t : ℝ) (w : EuclideanSpace ℝ ι)
    (hrep : ∀ y, channelTestedExponent prior s z t w y =
      (∑ i, a i*channelTestedExponent prior s z (u i) (x i) y) +
        c*⟪z-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫) :
    jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior t w) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior t w) ≤
      ENNReal.ofReal (2*(∑ i, a i*(klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))).toReal) +
        1792*(|c| *positiveTrajectoryBudget L D Q δ/(1/80))^2) := by
  let μ := Channel.posterior prior s z
  let ν := fun i => Channel.posterior prior (u i) (x i)
  let A := fun y => ⟪z-Channel.posteriorMean prior s z,Channel.posteriorFluctuation prior s z y⟫
  have hAm : Measurable A :=
    (continuous_const.inner continuous_id).measurable.comp
      (measurable_posteriorFluctuation (prior := prior) s z)
  have hUi := (memLp_posteriorFluctuation_posterior (prior := prior) s z s z).integrable
    (by norm_num : (1:ENNReal)≤2)
  have hAi : Integrable A μ := hUi.const_inner _
  have hA0 : (∫ y, A y ∂μ)=0 := by
    dsimp [A,μ]
    rw [integral_inner hUi,Channel.integral_posteriorFluctuation,inner_zero_right]
  have hAdom (y) : |A y|≤channelExpMomentStatistic prior s z y := by
    dsimp [A,channelExpMomentStatistic,eulerTiltStatistic]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hcom := hT.common_exp
  obtain ⟨he,hJ,hB⟩ := jeffreysDiv_real_tilted_interpolation_le ν
    (fun i => posterior_absolutelyContinuous_posterior prior s (u i) z (x i))
    (fun i => klDiv_posterior_pair_ne_top prior s (u i) z (x i)) a ha hcap
    A (channelExpMomentStatistic prior s z) hAm hAi hA0
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z) hAdom
    (1/80) (positiveTrajectoryBudget L D Q δ) c (by norm_num) hT.one_le_budget hc hcom.1.1 hcom.1.2
  let f := fun y => (∑ i, a i*llr (ν i) μ y)+c*A y
  let C := ∑ i, a i*Real.log (∫ y, Real.exp (channelTestedExponent prior s z (u i) (x i) y) ∂μ)
  have hlogs : ∀ᵐ y ∂μ, ∀ i, llr (ν i) μ y = channelTestedExponent prior s z (u i) (x i) y -
      Real.log (∫ y, Real.exp (channelTestedExponent prior s z (u i) (x i) y) ∂μ) :=
    (Filter.eventually_all).2 (fun i => llr_posterior_pair_rev_eq prior s (u i) z (x i))
  have hshift : channelTestedExponent prior s z t w =ᵐ[μ] fun y => f y+C := by
    filter_upwards [hlogs] with y hy
    rw [hrep]
    dsimp [f,C]
    simp_rw [hy,mul_sub,Finset.sum_sub_distrib]
    dsimp [A]
    ring
  have hlaw : Channel.posterior prior t w = μ.tilted f := by
    calc
      _ = μ.tilted (channelTestedExponent prior s z t w) := posterior_pair_eq_tilted prior s t z w
      _ = μ.tilted (fun y => f y+C) := tilted_congr hshift
      _ = μ.tilted f := real_tilt_add_const he C
  rw [hlaw]
  exact ⟨hJ,hB⟩

end SqrtDiffusion.Posterior
