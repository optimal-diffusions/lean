import SqrtDiffusion.Posterior.ChannelEulerTilt

/-! # Dimension-free real channel covariance transport -/

noncomputable section
open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem integral_centered_inner_mul_eq_raw (U : Ω → E) (hU : MemLp U 2 μ) (v w : E) :
    (∫ x, ⟪v, U x - ∫ y, U y ∂μ⟫ * ⟪w, U x - ∫ y, U y ∂μ⟫ ∂μ) =
      (∫ x, ⟪v, U x⟫ * ⟪w, U x⟫ ∂μ) -
        ⟪v, ∫ x, U x ∂μ⟫ * ⟪w, ∫ x, U x ∂μ⟫ := by
  have hi := hU.integrable (by norm_num)
  have h := covariance_eq_sub (hU.const_inner (𝕜 := ℝ) v) (hU.const_inner (𝕜 := ℝ) w)
  unfold covariance at h
  rw [integral_inner hi v, integral_inner hi w] at h
  simpa only [inner_sub_right, Pi.mul_apply] using h

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem posteriorCovariance_inner_eq_fluctuation (s : ℝ) (z v w : EuclideanSpace ℝ ι) :
    ⟪Channel.posteriorCovariance prior s z v, w⟫ =
      ∫ x, ⟪v, Channel.posteriorFluctuation prior s z x⟫ *
        ⟪w, Channel.posteriorFluctuation prior s z x⟫ ∂Channel.posterior prior s z := by
  rw [Channel.posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply,
    covarianceBilin_apply (Channel.memLp_signalPosterior_nat prior s z 2)]
  change (∫ y, ⟪v, y - Channel.posteriorMean prior s z⟫ *
    ⟪w, y - Channel.posteriorMean prior s z⟫ ∂(Channel.posterior prior s z).map (fun x => Real.exp s • x)) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  rfl

def channelCovarianceMatrix (s : ℝ) (z : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  ⟪Channel.posteriorCovariance prior s z (EuclideanSpace.basisFun ι ℝ i),
    EuclideanSpace.basisFun ι ℝ j⟫

theorem channelCovarianceMatrix_eq_secondMomentMatrix (s : ℝ) (z : EuclideanSpace ℝ ι) :
    channelCovarianceMatrix prior s z =
      secondMomentMatrix (μ := Channel.posterior prior s z) (Channel.posteriorFluctuation prior s z) := by
  funext i j
  unfold channelCovarianceMatrix secondMomentMatrix
  rw [posteriorCovariance_inner_eq_fluctuation]
  simp only [EuclideanSpace.basisFun_inner]

theorem frobeniusSq_channelCovarianceMatrix (s : ℝ) (z : EuclideanSpace ℝ ι) :
    frobeniusSq (channelCovarianceMatrix prior s z) =
      frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior s z)
        (Channel.posteriorFluctuation prior s z)) := by
  rw [channelCovarianceMatrix_eq_secondMomentMatrix]

theorem integral_posteriorFluctuation_inner_sq_eq_frobeniusSq (s : ℝ) (z : EuclideanSpace ℝ ι) :
    (∫ x, ∫ y, ⟪Channel.posteriorFluctuation prior s z x,
      Channel.posteriorFluctuation prior s z y⟫ ^ 2
      ∂Channel.posterior prior s z ∂Channel.posterior prior s z) =
      frobeniusSq (channelCovarianceMatrix prior s z) := by
  rw [channelCovarianceMatrix_eq_secondMomentMatrix]
  apply integral_inner_sq_eq_frobeniusSq
  intro i j
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior s z) := by
    simpa only [Nat.cast_ofNat] using Channel.memLp_posteriorFluctuation prior s z 2
  have hi := (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable_mul
    (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ j))
  change Integrable (fun x => ⟪EuclideanSpace.basisFun ι ℝ i, Channel.posteriorFluctuation prior s z x⟫ *
    ⟪EuclideanSpace.basisFun ι ℝ j, Channel.posteriorFluctuation prior s z x⟫) (Channel.posterior prior s z) at hi
  simpa only [EuclideanSpace.basisFun_inner] using hi

theorem integrable_posteriorFluctuation_replica_inner_sq (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Integrable (fun xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ⟪Channel.posteriorFluctuation prior s z xy.1,
        Channel.posteriorFluctuation prior s z xy.2⟫ ^ 2)
      ((Channel.posterior prior s z).prod (Channel.posterior prior s z)) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior s z) := by
    simpa only [Nat.cast_ofNat] using Channel.memLp_posteriorFluctuation prior s z 2
  have hi := hU.integrable_norm_pow'
  refine (hi.mul_prod hi).mono' (by unfold Channel.posteriorFluctuation; fun_prop) ?_
  filter_upwards [] with xy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (Channel.posteriorFluctuation prior s z xy.1) (Channel.posteriorFluctuation prior s z xy.2)) 2
  simpa only [sq_abs, mul_pow] using h

theorem integral_prod_posteriorFluctuation_inner_sq_eq_frobeniusSq (s : ℝ) (z : EuclideanSpace ℝ ι) :
    (∫ xy : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ⟪Channel.posteriorFluctuation prior s z xy.1,
        Channel.posteriorFluctuation prior s z xy.2⟫ ^ 2
      ∂(Channel.posterior prior s z).prod (Channel.posterior prior s z)) =
      frobeniusSq (channelCovarianceMatrix prior s z) := by
  rw [integral_prod _ (integrable_posteriorFluctuation_replica_inner_sq prior s z)]
  exact integral_posteriorFluctuation_inner_sq_eq_frobeniusSq prior s z

theorem integrable_channelEuler_weighted_inner_mul (s τ : ℝ) (z Δ v w : EuclideanSpace ℝ ι) :
    Integrable (fun x => Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
      (⟪v, Channel.posteriorFluctuation prior s z x⟫ *
        ⟪w, Channel.posteriorFluctuation prior s z x⟫)) (Channel.posterior prior s z) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) := by
    simpa only [Nat.cast_ofNat] using memLp_channelEulerFluctuation_later prior s τ z Δ 2
  have h := (hU.const_inner (𝕜 := ℝ) v).integrable_mul (hU.const_inner (𝕜 := ℝ) w)
  rw [posterior_channelEuler_eq_tilted] at h
  exact (integrable_tilted_iff (integrable_exp_channelEulerTiltExponent prior s τ z Δ) _).1 h

theorem channelEuler_fluctuation_later (s τ : ℝ) (z Δ x : EuclideanSpace ℝ ι) :
    Channel.posteriorFluctuation prior (s + τ) (channelEulerPoint prior s τ z Δ) x =
      Real.exp τ • (Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ) := by
  unfold Channel.posteriorFluctuation
  rw [posteriorMean_channelEuler, Real.exp_add]
  module

theorem posteriorCovariance_channelEuler_centered (s τ : ℝ) (z Δ v w : EuclideanSpace ℝ ι) :
    ⟪Channel.posteriorCovariance prior (s + τ) (channelEulerPoint prior s τ z Δ) v, w⟫ =
      Real.exp τ ^ 2 * (∫ x,
        ⟪v, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫ *
        ⟪w, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫
        ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) := by
  rw [posteriorCovariance_inner_eq_fluctuation]
  simp_rw [channelEuler_fluctuation_later, inner_smul_right]
  have heq (x : EuclideanSpace ℝ ι) :
      (Real.exp τ * ⟪v, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫) *
      (Real.exp τ * ⟪w, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫) =
      Real.exp τ ^ 2 * (⟪v, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫ *
        ⟪w, Channel.posteriorFluctuation prior s z x - channelEulerTiltMean prior s τ z Δ⟫) := by ring
  simp_rw [heq]
  exact integral_const_mul _ _

theorem posteriorCovariance_channelEuler (s τ : ℝ) (z Δ v w : EuclideanSpace ℝ ι) :
    ⟪Channel.posteriorCovariance prior (s + τ) (channelEulerPoint prior s τ z Δ) v, w⟫ =
      Real.exp τ ^ 2 *
        ((∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
          (⟪v, Channel.posteriorFluctuation prior s z x⟫ * ⟪w, Channel.posteriorFluctuation prior s z x⟫)
          ∂Channel.posterior prior s z) /
          (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z) -
        ⟪v, channelEulerTiltMean prior s τ z Δ⟫ * ⟪w, channelEulerTiltMean prior s τ z Δ⟫) := by
  rw [posteriorCovariance_channelEuler_centered, channelEulerTiltMean_eq_integral_later,
    integral_centered_inner_mul_eq_raw _ (memLp_channelEulerFluctuation_later prior s τ z Δ 2)]
  rw [← channelEulerTiltMean_eq_integral_later]
  congr 2
  rw [posterior_channelEuler_eq_tilted, integral_tilted]
  simp only [smul_eq_mul]
  have heq (x : EuclideanSpace ℝ ι) :
      (Real.exp (channelEulerTiltExponent prior s τ z Δ x) /
        ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂Channel.posterior prior s z) *
        (⟪v, Channel.posteriorFluctuation prior s z x⟫ * ⟪w, Channel.posteriorFluctuation prior s z x⟫) =
      (Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
        (⟪v, Channel.posteriorFluctuation prior s z x⟫ * ⟪w, Channel.posteriorFluctuation prior s z x⟫)) /
        (∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂Channel.posterior prior s z) := by ring
  simp_rw [heq]
  exact integral_div _ _

end SqrtDiffusion.Posterior
