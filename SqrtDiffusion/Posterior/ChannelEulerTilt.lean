import SqrtDiffusion.Channel.TimeScore
import SqrtDiffusion.Posterior.MatchedMean

/-! # Real Euler-offset changes of the actual Gaussian posterior -/

noncomputable section
open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def channelEulerExponent (v : ℝ) (r Δ u : E) : ℝ :=
  ⟪(v - 1) • r + v • Δ, u⟫ - (v ^ 2 - 1) * ‖u‖ ^ 2 / 2

theorem channelEuler_norm_difference (v : ℝ) (r Δ u : E) :
    -‖r + Δ - v • u‖ ^ 2 / 2 + ‖r - u‖ ^ 2 / 2 =
      channelEulerExponent v r Δ u - ⟪r, Δ⟫ - ‖Δ‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [channelEulerExponent, inner_add_left, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm Δ r]
  ring

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def channelEulerPoint (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) : (EuclideanSpace ℝ ι) :=
  z + (Real.exp τ - 1) • Channel.posteriorMean prior s z + Δ

def channelEulerTiltExponent (s τ : ℝ) (z Δ x : (EuclideanSpace ℝ ι)) : ℝ :=
  channelEulerExponent (Real.exp τ) (z - Channel.posteriorMean prior s z) Δ
    (Channel.posteriorFluctuation prior s z x)

theorem channelEuler_residual (s τ : ℝ) (z Δ x : (EuclideanSpace ℝ ι)) :
    channelEulerPoint prior s τ z Δ - Real.exp (s + τ) • x =
      (z - Channel.posteriorMean prior s z) + Δ -
        Real.exp τ • Channel.posteriorFluctuation prior s z x := by
  unfold channelEulerPoint Channel.posteriorFluctuation
  rw [Real.exp_add, mul_smul, smul_sub, sub_smul, one_smul]
  module

theorem channelEuler_quadratic_difference (s τ : ℝ) (z Δ x : (EuclideanSpace ℝ ι)) :
    -‖channelEulerPoint prior s τ z Δ - Real.exp (s + τ) • x‖ ^ 2 / 2 +
      ‖z - Real.exp s • x‖ ^ 2 / 2 = channelEulerTiltExponent prior s τ z Δ x -
        ⟪z - Channel.posteriorMean prior s z, Δ⟫ - ‖Δ‖ ^ 2 / 2 := by
  rw [channelEuler_residual]
  have heq : z - Real.exp s • x =
      (z - Channel.posteriorMean prior s z) - Channel.posteriorFluctuation prior s z x := by
    unfold Channel.posteriorFluctuation
    abel
  rw [heq]
  exact channelEuler_norm_difference _ _ _ _

theorem channelEuler_likelihood_product (s τ : ℝ) (z Δ x : (EuclideanSpace ℝ ι)) :
    Channel.quadraticWeight (Real.exp s) z x * Real.exp (channelEulerTiltExponent prior s τ z Δ x) =
      Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2) *
        Channel.quadraticWeight (Real.exp (s + τ)) (channelEulerPoint prior s τ z Δ) x := by
  unfold Channel.quadraticWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h := channelEuler_quadratic_difference prior s τ z Δ x
  linarith

theorem integrable_exp_channelEulerTiltExponent (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) :
    Integrable (fun x => Real.exp (channelEulerTiltExponent prior s τ z Δ x))
      (Channel.posterior prior s z) := by
  change Integrable _ (prior.tilted (fun x => -‖z - Real.exp s • x‖ ^ 2 / 2))
  rw [integrable_tilted_iff (Channel.integrable_quadraticWeight prior (Real.exp s) z)]
  simp only [smul_eq_mul]
  simp_rw [show ∀ x, Real.exp (-‖z - Real.exp s • x‖ ^ 2 / 2) *
    Real.exp (channelEulerTiltExponent prior s τ z Δ x) =
    Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2) *
    Channel.quadraticWeight (Real.exp (s + τ)) (channelEulerPoint prior s τ z Δ) x from
      channelEuler_likelihood_product prior s τ z Δ]
  exact (Channel.integrable_quadraticWeight prior (Real.exp (s + τ)) _).const_mul _

theorem integral_exp_channelEulerTiltExponent (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) :
    ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z =
      Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2) *
        Channel.normalizer prior (s + τ) (channelEulerPoint prior s τ z Δ) / Channel.normalizer prior s z := by
  change (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x)
    ∂prior.tilted (fun x => -‖z - Real.exp s • x‖ ^ 2 / 2)) = _
  rw [integral_exp_tilted]
  have heq (x : EuclideanSpace ℝ ι) : Real.exp (-‖z - Real.exp s • x‖ ^ 2 / 2 +
      channelEulerTiltExponent prior s τ z Δ x) =
      Real.exp (⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2) *
        Channel.quadraticWeight (Real.exp (s + τ)) (channelEulerPoint prior s τ z Δ) x := by
    rw [Real.exp_add]
    exact channelEuler_likelihood_product prior s τ z Δ x
  simp only [Pi.add_apply]
  simp_rw [heq]
  rw [integral_const_mul]
  rfl

theorem channelEuler_partition_pos (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) :
    0 < ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z := by
  rw [integral_exp_channelEulerTiltExponent]
  exact div_pos (mul_pos (Real.exp_pos _) (Channel.normalizer_pos prior _ _))
    (Channel.normalizer_pos prior _ _)

theorem posterior_channelEuler_eq_tilted (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) :
    Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      (Channel.posterior prior s z).tilted (channelEulerTiltExponent prior s τ z Δ) := by
  let f := fun x : (EuclideanSpace ℝ ι) => -‖channelEulerPoint prior s τ z Δ - Real.exp (s + τ) • x‖ ^ 2 / 2
  let c := ⟪z - Channel.posteriorMean prior s z, Δ⟫ + ‖Δ‖ ^ 2 / 2
  change prior.tilted f = (prior.tilted (fun x => -‖z - Real.exp s • x‖ ^ 2 / 2)).tilted _
  rw [tilted_tilted (Channel.integrable_quadraticWeight prior (Real.exp s) z)]
  have heq : (fun x => -‖z - Real.exp s • x‖ ^ 2 / 2) +
      channelEulerTiltExponent prior s τ z Δ = f + fun _ => c := by
    funext x
    dsimp [f, c]
    have h := channelEuler_quadratic_difference prior s τ z Δ x
    linarith
  rw [heq, ← tilted_tilted (Channel.integrable_quadraticWeight prior (Real.exp (s + τ)) _)]
  have : IsProbabilityMeasure (prior.tilted f) :=
    isProbabilityMeasure_tilted (Channel.integrable_quadraticWeight prior (Real.exp (s + τ)) _)
  exact (tilted_const _ _).symm

theorem posterior_channelEuler_eq_withDensity (s τ : ℝ) (z Δ : (EuclideanSpace ℝ ι)) :
    Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      (Channel.posterior prior s z).withDensity (fun x => ENNReal.ofReal
        (Real.exp (channelEulerTiltExponent prior s τ z Δ x) /
          ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂Channel.posterior prior s z)) :=
  posterior_channelEuler_eq_tilted prior s τ z Δ

def channelEulerTiltMean (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) ∂Channel.posterior prior s z)⁻¹ •
    ∫ x, Real.exp (channelEulerTiltExponent prior s τ z Δ x) •
      Channel.posteriorFluctuation prior s z x ∂Channel.posterior prior s z

theorem memLp_channelEulerFluctuation_later (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) (n : ℕ) :
    MemLp (Channel.posteriorFluctuation prior s z) n
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) := by
  exact ((Channel.memLp_posterior_nat prior _ _ n).const_smul (Real.exp s)).sub (memLp_const _)

theorem integrable_channelEuler_weighted_fluctuation (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (fun x => Real.exp (channelEulerTiltExponent prior s τ z Δ x) •
      Channel.posteriorFluctuation prior s z x) (Channel.posterior prior s z) := by
  have h := (memLp_channelEulerFluctuation_later prior s τ z Δ 2).integrable (by norm_num)
  rw [posterior_channelEuler_eq_tilted] at h
  exact (integrable_tilted_iff (integrable_exp_channelEulerTiltExponent prior s τ z Δ) _).1 h

theorem integrable_channelEuler_weighted_fluctuation_sq (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Integrable (fun x => Real.exp (channelEulerTiltExponent prior s τ z Δ x) *
      ‖Channel.posteriorFluctuation prior s z x‖ ^ 2) (Channel.posterior prior s z) := by
  have h := (memLp_channelEulerFluctuation_later prior s τ z Δ 2).integrable_norm_pow'
  rw [posterior_channelEuler_eq_tilted] at h
  exact (integrable_tilted_iff (integrable_exp_channelEulerTiltExponent prior s τ z Δ) _).1 h

theorem channelEulerTiltMean_eq_integral_later (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    channelEulerTiltMean prior s τ z Δ =
      ∫ x, Channel.posteriorFluctuation prior s z x
        ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) := by
  rw [posterior_channelEuler_eq_tilted, integral_tilted]
  unfold channelEulerTiltMean
  simp only [div_eq_inv_mul, mul_smul]
  exact (integral_smul _ _).symm

theorem posteriorMean_channelEuler (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      Real.exp τ • (Channel.posteriorMean prior s z + channelEulerTiltMean prior s τ z Δ) := by
  rw [Channel.posteriorMean_eq_integral, channelEulerTiltMean_eq_integral_later]
  have heq (x : EuclideanSpace ℝ ι) : Real.exp (s + τ) • x =
      Real.exp τ • (Channel.posteriorMean prior s z + Channel.posteriorFluctuation prior s z x) := by
    unfold Channel.posteriorFluctuation
    rw [Real.exp_add]
    module
  simp_rw [heq]
  rw [integral_smul, integral_add (integrable_const _)
    ((memLp_channelEulerFluctuation_later prior s τ z Δ 2).integrable (by norm_num))]
  simp

theorem channelEulerExponent_matched_algebra (v a : ℝ) (r g u : EuclideanSpace ℝ ι) :
    channelEulerExponent v r ((v - 1) • r + (Real.sqrt a * v) • g) u =
      (v ^ 2 - 1) * ⟪r, u⟫ + Real.sqrt a * v ^ 2 * ⟪g, u⟫ -
        (v ^ 2 - 1) * ‖u‖ ^ 2 / 2 := by
  simp only [channelEulerExponent, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

def matchedMeanChannelDisplacement (a : ℝ) (r g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((Real.sqrt (1 + a))⁻¹ - 1) • r +
    (Real.sqrt a * (Real.sqrt (1 + a))⁻¹) • g

theorem channelEulerPoint_matched (s a : ℝ) (ha : 0 ≤ a) (z g : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s (-Real.log (Real.sqrt (1 + a))) z
      (matchedMeanChannelDisplacement a (z - Channel.posteriorMean prior s z) g) =
    (Real.sqrt (1 + a))⁻¹ • (z + Real.sqrt a • g) := by
  have hb : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 (by positivity)
  unfold channelEulerPoint matchedMeanChannelDisplacement
  rw [Real.exp_neg, Real.exp_log hb]
  module

theorem channelEulerTiltExponent_matched (s a : ℝ) (ha : 0 ≤ a) (z g x : EuclideanSpace ℝ ι) :
    channelEulerTiltExponent prior s (-Real.log (Real.sqrt (1 + a))) z
      (matchedMeanChannelDisplacement a (z - Channel.posteriorMean prior s z) g) x =
    matchedMeanExponent a (z - Channel.posteriorMean prior s z) g
      (Channel.posteriorFluctuation prior s z x) := by
  have hb : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 (by positivity)
  unfold channelEulerTiltExponent matchedMeanChannelDisplacement
  rw [Real.exp_neg, Real.exp_log hb, channelEulerExponent_matched_algebra,
    inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + a)]
  unfold matchedMeanExponent
  rw [real_inner_comm g (Channel.posteriorFluctuation prior s z x)]
  field_simp
  ring

theorem channelEulerTiltMean_matched (s a : ℝ) (ha : 0 ≤ a) (z g : EuclideanSpace ℝ ι) :
    channelEulerTiltMean prior s (-Real.log (Real.sqrt (1 + a))) z
      (matchedMeanChannelDisplacement a (z - Channel.posteriorMean prior s z) g) =
    matchedMean (Channel.posterior prior s z) a (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z) g := by
  unfold channelEulerTiltMean matchedMean matchedMeanPartition matchedMeanNumerator
  simp_rw [channelEulerTiltExponent_matched prior s a ha]

theorem matchedMean_eq_rescaled_anchor_offset (s a : ℝ) (ha : 0 ≤ a) (z g : EuclideanSpace ℝ ι) :
    matchedMean (Channel.posterior prior s z) a (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z) g =
    Real.sqrt (1 + a) • Channel.posteriorMean prior (s - Real.log (Real.sqrt (1 + a)))
      ((Real.sqrt (1 + a))⁻¹ • (z + Real.sqrt a • g)) - Channel.posteriorMean prior s z := by
  have hb : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 (by positivity)
  have h := posteriorMean_channelEuler prior s (-Real.log (Real.sqrt (1 + a))) z
    (matchedMeanChannelDisplacement a (z - Channel.posteriorMean prior s z) g)
  rw [channelEulerPoint_matched prior s a ha, channelEulerTiltMean_matched prior s a ha,
    Real.exp_neg, Real.exp_log hb] at h
  change _ = Real.sqrt (1 + a) • Channel.posteriorMean prior
    (s + -Real.log (Real.sqrt (1 + a))) _ - _
  rw [h, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  abel

/-- A concrete channel consumer of the generic matched mean, with actual time/scale factors. -/
theorem matched_channel_anchor_memLp_bound (s a p : ℝ) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (z : EuclideanSpace ℝ ι) (D : ℝ) (hD : 0 < D)
    (hexp : Integrable (fun x => Real.exp (matchedMeanStatistic (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z x) / D)) (Channel.posterior prior s z))
    (hbound : ∫ x, Real.exp (matchedMeanStatistic (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z x) / D) ∂Channel.posterior prior s z ≤ 2)
    (hsmall : a * p * D ≤ 1 / 32) :
    MemLp (fun g => Real.sqrt (1 + a) •
      Channel.posteriorMean prior (s - Real.log (Real.sqrt (1 + a)))
        ((Real.sqrt (1 + a))⁻¹ • (z + Real.sqrt a • g)) - Channel.posteriorMean prior s z)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => Real.sqrt (1 + a) •
      Channel.posteriorMean prior (s - Real.log (Real.sqrt (1 + a)))
        ((Real.sqrt (1 + a))⁻¹ • (z + Real.sqrt a • g)) - Channel.posteriorMean prior s z)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (5 * Real.sqrt (a * p) * D) := by
  have h := matchedMean_memLp_bound a p ha hp (z - Channel.posteriorMean prior s z)
    (Channel.posteriorFluctuation prior s z) (by unfold Channel.posteriorFluctuation; fun_prop)
    D hD hexp hbound (Channel.integral_posteriorFluctuation prior s z) hsmall
  have heq : matchedMean (Channel.posterior prior s z) a (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z) = fun g => Real.sqrt (1 + a) •
      Channel.posteriorMean prior (s - Real.log (Real.sqrt (1 + a)))
        ((Real.sqrt (1 + a))⁻¹ • (z + Real.sqrt a • g)) - Channel.posteriorMean prior s z :=
    funext fun g => matchedMean_eq_rescaled_anchor_offset prior s a ha z g
  rwa [heq] at h

end SqrtDiffusion.Posterior
