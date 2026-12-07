import SqrtDiffusion.Posterior.InterpolationSmallness
import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Posterior.ChannelEulerCovariance
import SqrtDiffusion.Posterior.ExponentialMoments
import SqrtDiffusion.Posterior.EulerTiltExponent

/-!
# Adapter from the actual channel posteriors to the interpolation lemma (module M3)

This module instantiates T3's abstract posterior-interpolation theorems
(`InterpolationSmallness`) at the actual Gaussian-channel posteriors:

* reference law `μ = Channel.posterior prior s z` (the posterior at the starting point `(s,z)`),
* tested laws `ν_i = Channel.posterior prior (u i) (x i)` with `s ≤ u i`,
* signal `Y_s = e^s X_0`, i.e. `fun y => Real.exp s • y`, on the data space.

Contents.

1. Absolute continuity and the likelihood ratio in the direction T3 consumes:
   `llr ν_i μ = f_i - log ∫ e^{f_i} dμ` almost everywhere, with `f_i` the Euler exponent
   (`llr_posterior_pair_rev`). The normalized density is invariant under scaling the
   weight (`normalizedDensity_const_mul`) and respects almost-everywhere equality
   (`normalizedDensity_congr_ae`), so the interpolation likelihood `H_0` is, almost everywhere,
   the normalized exponential of the natural-parameter combination `∑ σ_i f_i`
   (`normalizedDensity_interpolationWeight_posterior_ae`).
2. Time rescaling: the covariance of `Y_s` under `ν_i` is `e^{2(s-u_i)}` times
   `channelCovarianceMatrix prior u_i x_i`, and its mean is `e^{s-u_i} m_{u_i}(x_i)`.
3. The actual-law versions of the conclusions (a), (b), (c) of the interpolation lemma
   (`posteriorInterpolation_actual_*`) with the manuscript's hypotheses.
4. The exponential moment bound `eq:exp-moment` at the tested points implies
   `eq:common-exp-moment` (common centre `m_s`, residual `r_s`), with explicit constants
   (`PosteriorTestedHyp.common_exp_moment`, `PosteriorTestedHyp.common_exp_moment_family`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Absolute continuity and the likelihood ratio -/

/-- The tested posterior is absolutely continuous with respect to the starting-point posterior
(the direction `ν_i ≪ μ` consumed by T3). -/
theorem posterior_absolutelyContinuous_posterior (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    Channel.posterior prior u x ≪ Channel.posterior prior s z :=
  (Channel.posterior_absolutelyContinuous prior u x).trans
    (Channel.absolutelyContinuous_posterior prior s z)

/-- The log likelihood ratio `log dν_{u,x}/dν_{s,z}` in the direction consumed by T3
(`llr ν_i μ`), as the Euler exponent minus the log partition function. This is the companion of
`llr_posterior_pair`, which has the opposite direction. -/
theorem llr_posterior_pair_rev (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    llr (Channel.posterior prior u x) (Channel.posterior prior s z) =ᵐ[Channel.posterior prior s z]
      fun y => channelEulerTiltExponent prior s (u - s) z
        (channelPosteriorPairDisplacement prior s u z x) y -
        Real.log (∫ y, Real.exp (channelEulerTiltExponent prior s (u - s) z
          (channelPosteriorPairDisplacement prior s u z x) y) ∂Channel.posterior prior s z) := by
  rw [posterior_pair_eq_tilted prior s u z x]
  have h := llr_tilted_left (μ := Channel.posterior prior s z) (ν := Channel.posterior prior s z)
    (f := channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x))
    (Measure.AbsolutelyContinuous.refl _)
    (integrable_exp_channelEulerTiltExponent prior s (u - s) z
      (channelPosteriorPairDisplacement prior s u z x))
    (by
      have hm : Measurable (channelEulerTiltExponent prior s (u - s) z
          (channelPosteriorPairDisplacement prior s u z x)) := by
        unfold channelEulerTiltExponent channelEulerExponent Channel.posteriorFluctuation
        fun_prop
      exact hm.aemeasurable)
  filter_upwards [h, llr_self (Channel.posterior prior s z)] with y hy hself
  simp only [hy, hself, Pi.zero_apply, add_zero]

/-- Real part of the conversion: in the T3 direction, the exponentiated log likelihood ratio is the
Radon--Nikodym derivative `dν_{u,x}/dν_{s,z}`. -/
theorem exp_llr_posterior_pair_rev_ae (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    (fun y => Real.exp (llr (Channel.posterior prior u x) (Channel.posterior prior s z) y))
      =ᵐ[Channel.posterior prior s z]
      fun y => ((Channel.posterior prior u x).rnDeriv (Channel.posterior prior s z) y).toReal :=
  exp_reverse_llr_eq_rnDeriv (posterior_pair_absolutelyContinuous prior s u z x)

/-! ### Scaling invariance and almost-everywhere congruence of the normalized density -/

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)

theorem partition_const_mul (c : ℂ) (w : Ω → ℂ) :
    partition ρ (fun x => c * w x) = c * partition ρ w := by
  unfold partition
  exact integral_const_mul c w

/-- Rescaling the weight by a non-zero constant does not change the normalized density; this holds
even without integrability, with Mathlib's totalized integral. -/
theorem normalizedDensity_const_mul {c : ℂ} (hc : c ≠ 0) (w : Ω → ℂ) :
    normalizedDensity ρ (fun x => c * w x) = normalizedDensity ρ w := by
  funext x
  unfold normalizedDensity
  rw [partition_const_mul]
  field_simp [hc]

theorem partition_congr_ae {w w' : Ω → ℂ} (h : w =ᵐ[ρ] w') : partition ρ w = partition ρ w' :=
  integral_congr_ae h

theorem normalizedDensity_congr_ae {w w' : Ω → ℂ} (h : w =ᵐ[ρ] w') :
    normalizedDensity ρ w =ᵐ[ρ] normalizedDensity ρ w' := by
  have hp := partition_congr_ae ρ h
  filter_upwards [h] with x hx
  unfold normalizedDensity
  rw [hx, hp]

end Normalized

/-! ### The interpolation likelihood in natural-parameter form -/

/-- The Euler exponent `f_i` relating the tested posterior `ν_{u,x}` to the posterior `ν_{s,z}`:
`ν_{u,x} = (ν_{s,z}).tilted f`. -/
def channelTestedExponent (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → ℝ :=
  channelEulerTiltExponent prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)

/-- The log likelihood ratio `llr ν_i μ` is a constant shift of the Euler exponent `f_i`. -/
theorem llr_posterior_pair_rev_eq (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    llr (Channel.posterior prior u x) (Channel.posterior prior s z) =ᵐ[Channel.posterior prior s z]
      fun y => channelTestedExponent prior s z u x y -
        Real.log (∫ y, Real.exp (channelTestedExponent prior s z u x y) ∂Channel.posterior prior s z) :=
  llr_posterior_pair_rev prior s u z x

variable {κ : Type*}

/-- The unnormalized interpolation weight of T3, built from the actual log likelihood ratios,
agrees almost everywhere with a non-zero constant times the exponential of the natural-parameter
combination `∑ σ_i f_i`. -/
theorem interpolationWeight_posterior_ae (t : Finset κ) (σ : κ → ℂ) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    interpolationWeight t σ (fun i => llr (Channel.posterior prior (u i) (x i))
        (Channel.posterior prior s z)) =ᵐ[Channel.posterior prior s z]
      fun y => Complex.exp (-(∑ i ∈ t, σ i * ((Real.log (∫ y, Real.exp
          (channelTestedExponent prior s z (u i) (x i) y) ∂Channel.posterior prior s z) : ℝ) : ℂ))) *
        Complex.exp (∑ i ∈ t, σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ)) := by
  have hall : ∀ᵐ y ∂Channel.posterior prior s z, ∀ i ∈ t,
      llr (Channel.posterior prior (u i) (x i)) (Channel.posterior prior s z) y =
        channelTestedExponent prior s z (u i) (x i) y -
          Real.log (∫ y, Real.exp (channelTestedExponent prior s z (u i) (x i) y)
            ∂Channel.posterior prior s z) :=
    (Filter.eventually_all_finset t).2 (fun i _ => llr_posterior_pair_rev_eq prior s (u i) z (x i))
  filter_upwards [hall] with y hy
  unfold interpolationWeight interpolationExponent
  rw [← Complex.exp_add]
  congr 1
  have hsum : ∑ i ∈ t, σ i * ((llr (Channel.posterior prior (u i) (x i))
      (Channel.posterior prior s z) y : ℝ) : ℂ) =
      ∑ i ∈ t, (σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ) -
        σ i * ((Real.log (∫ y, Real.exp (channelTestedExponent prior s z (u i) (x i) y)
          ∂Channel.posterior prior s z) : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hy i hi, Complex.ofReal_sub, mul_sub]
  rw [hsum, Finset.sum_sub_distrib]
  ring

/-- The normalized interpolation likelihood `H_0` of T3 (with actual log likelihood ratios) is,
almost everywhere, the normalized exponential of the natural-parameter combination
`∑ σ_i f_i`: the constant `exp (-∑ σ_i log Z_i)` cancels in the normalization. -/
theorem normalizedDensity_interpolationWeight_posterior_ae (t : Finset κ) (σ : κ → ℂ)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    normalizedDensity (Channel.posterior prior s z)
        (interpolationWeight t σ (fun i => llr (Channel.posterior prior (u i) (x i))
          (Channel.posterior prior s z))) =ᵐ[Channel.posterior prior s z]
      normalizedDensity (Channel.posterior prior s z)
        (fun y => Complex.exp (∑ i ∈ t, σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ))) := by
  refine (normalizedDensity_congr_ae _ (interpolationWeight_posterior_ae prior t σ u x s z)).trans ?_
  rw [normalizedDensity_const_mul _ (Complex.exp_ne_zero _)]

/-! ### Time rescaling of the signal `Y_s = e^s X_0` under a posterior at time `u` -/

section Rescaling

omit [IsProbabilityMeasure prior] in
theorem measurable_signal (s : ℝ) :
    Measurable (fun y : EuclideanSpace ℝ ι => Real.exp s • y) := by fun_prop

theorem memLp_signal_posterior (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    MemLp (fun y : EuclideanSpace ℝ ι => Real.exp s • y) 2 (Channel.posterior prior u x) := by
  have h := (Channel.memLp_posterior_nat prior u x 2).const_smul (Real.exp s)
  exact_mod_cast h

/-- The mean of `Y_s = e^s X_0` under `ν_{u,x}` is `e^{s-u}` times the normalized posterior mean
`m_u(x)`. -/
theorem integral_signal_posterior (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    (∫ y, Real.exp s • y ∂Channel.posterior prior u x) =
      Real.exp (s - u) • Channel.posteriorMean prior u x := by
  rw [integral_smul, Channel.posteriorMean_eq_smul_integral, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- The centered signal under `ν_{u,x}` is the normalized fluctuation, rescaled by `e^{s-u}`:
`Y_s - E Y_s = e^{s-u} (e^u X_0 - m_u(x))`. -/
theorem signal_sub_mean_posterior (s u : ℝ) (x y : EuclideanSpace ℝ ι) :
    Real.exp s • y - Real.exp (s - u) • Channel.posteriorMean prior u x =
      Real.exp (s - u) • Channel.posteriorFluctuation prior u x y := by
  unfold Channel.posteriorFluctuation
  rw [smul_sub, smul_smul, ← Real.exp_add]
  congr 3
  ring

theorem realCoordinateMean_signal_posterior (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    realCoordinateMean (Channel.posterior prior u x) (fun y => Real.exp s • y) =
      Real.exp (s - u) • Channel.posteriorMean prior u x := by
  rw [realCoordinateMean_eq_integral _ ((memLp_signal_posterior prior s u x).integrable (by norm_num)),
    integral_signal_posterior]

/-- The covariance of `Y_s` under `ν_{u,x}` is `e^{2(s-u)}` times the normalized covariance
`C_u(x)` (as a coordinate matrix). -/
theorem realCenteredSecondMoment_signal_posterior (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    realCenteredSecondMoment (Channel.posterior prior u x) (fun y => Real.exp s • y) =
      fun i j => Real.exp (s - u) ^ 2 * channelCovarianceMatrix prior u x i j := by
  funext i j
  unfold realCenteredSecondMoment
  rw [realCoordinateMean_signal_posterior, channelCovarianceMatrix_eq_secondMomentMatrix]
  unfold secondMomentMatrix
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [signal_sub_mean_posterior, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The Hilbert--Schmidt norm of the covariance of `Y_s` under `ν_{u,x}` is `e^{2(s-u)}` times
that of `C_u(x)`. -/
theorem sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior u x)
      (fun y => Real.exp s • y))) =
      Real.exp (s - u) ^ 2 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) := by
  rw [realCenteredSecondMoment_signal_posterior, sqrt_frobeniusSq_const_mul,
    abs_of_nonneg (by positivity)]

/-- **Time-rescaling adapter.** For `s ≤ u`, the hypothesis `|C_u(x)|_F ≤ L` of the tested point
gives T3's covariance hypothesis for `Y_s` under `ν_{u,x}`. -/
theorem sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le {s u : ℝ} (hsu : s ≤ u)
    (x : EuclideanSpace ℝ ι) {L : ℝ}
    (hL : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior u x)
      (fun y => Real.exp s • y))) ≤ L := by
  rw [sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior]
  have h1 : Real.exp (s - u) ^ 2 ≤ 1 := by
    have : Real.exp (s - u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact pow_le_one₀ (Real.exp_pos _).le this
  have h0 := Real.sqrt_nonneg (frobeniusSq (channelCovarianceMatrix prior u x))
  calc _ ≤ 1 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) :=
        mul_le_mul_of_nonneg_right h1 h0
    _ ≤ L := by rwa [one_mul]

/-- The same for the centered fluctuation `U = Y_s - m_s` of the starting point: translating `Y_s`
by `m_s` does not change the covariance. -/
theorem sqrt_frobeniusSq_realCenteredSecondMoment_fluctuation_le {s u : ℝ} (hsu : s ≤ u)
    (z x : EuclideanSpace ℝ ι) {L : ℝ}
    (hL : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior u x)
      (Channel.posteriorFluctuation prior s z))) ≤ L := by
  have hfirst : ∀ i, Integrable (fun y => (Real.exp s • y) i) (Channel.posterior prior u x) := fun i =>
    (memLp_real_coordinate _ (memLp_signal_posterior prior s u x) i).integrable (by norm_num)
  have h := realCenteredSecondMoment_sub_const (μ := Channel.posterior prior u x)
    (fun y => Real.exp s • y) (Channel.posteriorMean prior s z) hfirst
  have heq : Channel.posteriorFluctuation prior s z =
      fun y => Real.exp s • y - Channel.posteriorMean prior s z := rfl
  rw [heq, h]
  exact sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le prior hsu x hL

/-- The mean offset `ζ_i = m_i - m_s` of the manuscript, where `m_i = e^{s-u} m_u(x)` is the mean
of `Y_s` under `ν_{u,x}`. -/
def testedMeanOffset (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Real.exp (s - u) • Channel.posteriorMean prior u x - Channel.posteriorMean prior s z

/-- `ζ_i = E_{ν_i} Y_s - E_{ν_{s,z}} Y_s`. -/
theorem testedMeanOffset_eq (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) (x : EuclideanSpace ℝ ι) :
    testedMeanOffset prior s z u x =
      (∫ y, Real.exp s • y ∂Channel.posterior prior u x) -
        ∫ y, Real.exp s • y ∂Channel.posterior prior s z := by
  rw [integral_signal_posterior, integral_signal_posterior, testedMeanOffset]
  simp

end Rescaling

/-! ### Hypotheses of the interpolation lemma for actual posteriors -/

section Hypotheses

variable {κ : Type*}

/-- The kernel-valued tested laws are mutually absolutely continuous with `μ = ν_{s,z}`, and every
pairwise KL divergence is finite. The finiteness is `klDiv_posterior_pair_ne_top` and is used only
to give real meaning to `toReal`. -/
theorem klDiv_posterior_tested_ne_top (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : κ) :
    InformationTheory.klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) ≠ ∞ :=
  klDiv_posterior_pair_ne_top prior s (u i) z (x i)

/-- **Adapter for the KL threshold.** A pointwise real bound `KL(ν_{s,z} ‖ ν_{u_i,x_i}) ≤ δ` on `n`
tested points with `n δ ≤ interpolationUniformKLThreshold K σ₀` gives T3's extended KL-sum
hypothesis. -/
theorem sum_klDiv_posterior_le_of_pointwise (t : Finset κ) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) {δ K σ₀ : ℝ}
    (hδ : ∀ i ∈ t, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal ≤ δ)
    (hn : (t.card : ℝ) * δ ≤ interpolationUniformKLThreshold K σ₀) :
    ∑ i ∈ t, InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i)) ≤
      ENNReal.ofReal (interpolationUniformKLThreshold K σ₀) := by
  by_cases ht : t.Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty] at ht
    subst ht
    simp
  have hδ0 : 0 ≤ δ := by
    obtain ⟨i, hi⟩ := ht
    exact ENNReal.toReal_nonneg.trans (hδ i hi)
  have hpt : ∀ i ∈ t, InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal δ := by
    intro i hi
    rw [← ENNReal.ofReal_toReal (klDiv_posterior_tested_ne_top prior s z u x i)]
    exact ENNReal.ofReal_le_ofReal (hδ i hi)
  calc _ ≤ ∑ _i ∈ t, ENNReal.ofReal δ := Finset.sum_le_sum hpt
    _ = (t.card : ℝ≥0∞) * ENNReal.ofReal δ := by simp
    _ = ENNReal.ofReal ((t.card : ℝ) * δ) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal hn

/-- Hypotheses on the starting point and the tested points that do not involve the interpolation
coefficients: the tested times satisfy `s ≤ u_i`; the covariances of the starting point and of
every tested point satisfy `|C_{u_i}(x_i)|_F ≤ L` (the manuscript's `|C_{u_i}(x^{(i)})|_F ≲ L_h`,
`0 ≤ i ≤ n`); and the reverse KL sum `∑_i KL(ν_{s,z} ‖ ν_{u_i,x_i})` is at most `J ≤ 1/2`. -/
structure PosteriorTestedHyp (s : ℝ) (z : EuclideanSpace ℝ ι) (t : Finset κ) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (L J : ℝ) : Prop where
  time_ge : ∀ i ∈ t, s ≤ u i
  L_nonneg : 0 ≤ L
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L
  cov_tested : ∀ i ∈ t, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (u i) (x i))) ≤ L
  J_nonneg : 0 ≤ J
  J_le_half : J ≤ 1 / 2
  kl_le : ∑ i ∈ t, InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal J

section Tested

variable {prior}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L J : ℝ}

/-- T3's covariance hypothesis for `Y_s` under a tested posterior, from the covariance hypothesis
for `C_{u_i}(x_i)` (time rescaling, `s ≤ u_i`). -/
theorem PosteriorTestedHyp.cov_signal_tested (h : PosteriorTestedHyp prior s z t u x L J)
    {i : κ} (hi : i ∈ t) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior (u i) (x i))
      (fun y => Real.exp s • y))) ≤ L :=
  sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le prior (h.time_ge i hi) (x i)
    (h.cov_tested i hi)

theorem PosteriorTestedHyp.cov_signal_start (h : PosteriorTestedHyp prior s z t u x L J) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior s z)
      (fun y => Real.exp s • y))) ≤ L :=
  sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le prior le_rfl z h.cov_start

/-- Each real KL divergence is at most the sum bound `J`. -/
theorem PosteriorTestedHyp.klDiv_toReal_le (h : PosteriorTestedHyp prior s z t u x L J)
    {i : κ} (hi : i ∈ t) :
    (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal ≤ J := by
  have hs : InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal J :=
    (Finset.single_le_sum (f := fun i => InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))) (fun _ _ => bot_le) hi).trans h.kl_le
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rwa [ENNReal.toReal_ofReal h.J_nonneg] at this

theorem PosteriorTestedHyp.klDiv_toReal_le_half (h : PosteriorTestedHyp prior s z t u x L J)
    {i : κ} (hi : i ∈ t) :
    (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal ≤ 1 / 2 :=
  (h.klDiv_toReal_le hi).trans h.J_le_half

/-- **Mean offset (`eq:mean-H` applied to the tested posteriors).** The mean of `Y_s` under every
tested posterior is within `√(8 J L)` of `m_s`:
`|ζ_i|² ≤ 8 KL(ν_{s,z} ‖ ν_{u_i,x_i}) L ≤ 8 J L`, where `ζ_i = e^{s-u_i} m_{u_i}(x_i) - m_s`. -/
theorem PosteriorTestedHyp.norm_sq_meanOffset_le (h : PosteriorTestedHyp prior s z t u x L J)
    {i : κ} (hi : i ∈ t) :
    ‖testedMeanOffset prior s z (u i) (x i)‖ ^ 2 ≤
      8 * (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))).toReal * L := by
  have hm := norm_mean_sub_sq_le_finite_klDiv (μ := Channel.posterior prior s z)
    (ν := Channel.posterior prior (u i) (x i)) (fun y => Real.exp s • y)
    (memLp_signal_posterior prior s s z) (memLp_signal_posterior prior s (u i) (x i)) h.L_nonneg
    h.cov_signal_start (h.cov_signal_tested hi)
    (posterior_absolutelyContinuous_posterior prior s (u i) z (x i))
    (klDiv_posterior_tested_ne_top prior s z u x i) (h.klDiv_toReal_le_half hi)
  rw [testedMeanOffset_eq]
  exact hm

theorem PosteriorTestedHyp.norm_sq_meanOffset_le_J (h : PosteriorTestedHyp prior s z t u x L J)
    {i : κ} (hi : i ∈ t) :
    ‖testedMeanOffset prior s z (u i) (x i)‖ ^ 2 ≤ 8 * J * L :=
  (h.norm_sq_meanOffset_le hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.klDiv_toReal_le hi) (by norm_num))
      h.L_nonneg)

end Tested

end Hypotheses

/-! ### The actual-law conclusions (a), (b), (c) of the interpolation lemma -/

section Interpolation

variable {κ : Type*}

/-- The hypotheses of `lem:posterior-interpolation` instantiated at the actual posteriors
`ν_0 = ν_{s,z}` and `ν_i = ν_{u_i,x_i}` (`i ∈ t`), with signal `Y_s = e^s X_0`.

* `time_ge`: the tested times satisfy `s ≤ u_i`.
* `cov_start`, `cov_tested`: `|C_{u_i}(x_i)|_F ≤ L` at the starting point and at the tested points
  (the manuscript's `|C_{u_i}(x^{(i)})|_F ≲ L_h`, `0 ≤ i ≤ n`).
* `re_nonneg`, `im_le`, `mass_le`, `cap`, `K_nonneg`: `eq:interpolation-coefficients` with the
  fixed constants `K` (the sector bound `|Im ς_i| ≤ K Re ς_i`) and `σ₀` (`ς̄ ≤ σ₀ < 1/2`).
* `kl_small`: the sum of the KL divergences `KL(ν_{s,z} ‖ ν_{u_i,x_i})` is at most T3's uniform
  threshold `interpolationUniformKLThreshold K σ₀` (the manuscript's smallness of `J_*`). -/
structure PosteriorInterpolationHyp (s : ℝ) (z : EuclideanSpace ℝ ι) (t : Finset κ) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (K σ₀ L : ℝ) : Prop where
  time_ge : ∀ i ∈ t, s ≤ u i
  K_nonneg : 0 ≤ K
  cap : σ₀ < 1 / 2
  re_nonneg : ∀ i ∈ t, 0 ≤ (σ i).re
  im_le : ∀ i ∈ t, |(σ i).im| ≤ K * (σ i).re
  mass_le : ∑ i ∈ t, (σ i).re ≤ σ₀
  L_nonneg : 0 ≤ L
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L
  cov_tested : ∀ i ∈ t, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (u i) (x i))) ≤ L
  kl_small : ∑ i ∈ t, InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i)) ≤
    ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)

variable {prior}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {σ : κ → ℂ} {K σ₀ L : ℝ}

/-- The hypotheses on the starting point and tested points, with `J` the uniform KL threshold. -/
theorem PosteriorInterpolationHyp.tested
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    PosteriorTestedHyp prior s z t u x L (interpolationUniformKLThreshold K σ₀) :=
  { time_ge := h.time_ge
    L_nonneg := h.L_nonneg
    cov_start := h.cov_start
    cov_tested := h.cov_tested
    J_nonneg := (interpolationUniformKLThreshold_pos h.K_nonneg h.cap).le
    J_le_half := interpolationUniformKLThreshold_le_half K σ₀
    kl_le := h.kl_small }

theorem PosteriorInterpolationHyp.cov_signal_tested
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) {i : κ} (hi : i ∈ t) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior (u i) (x i))
      (fun y => Real.exp s • y))) ≤ L :=
  h.tested.cov_signal_tested hi

theorem PosteriorInterpolationHyp.cov_signal_start
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (Channel.posterior prior s z)
      (fun y => Real.exp s • y))) ≤ L :=
  h.tested.cov_signal_start

/-- **(a), second bound of `eq:interpolation-bounds`.** Normalization, `L²` membership and the
`L²(ν_{s,z})` bound of `H_ς - 1` for the actual interpolation likelihood. -/
theorem posteriorInterpolation_actual_L2
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    let μ := Channel.posterior prior s z
    let H₀ := normalizedDensity μ (interpolationWeight t σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ))
    (∫ y, H₀ y ∂μ) = 1 ∧ MemLp (fun y => H₀ y - 1) 2 μ ∧
      (∫ y, ‖H₀ y - 1‖ ^ 2 ∂μ) ≤ 4 * interpolationRemainderConstant K * (∑ i ∈ t, (σ i).re) *
        ∑ i ∈ t, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal :=
  normalized_interpolation_L2_of_uniform_KL t σ (fun i => Channel.posterior prior (u i) (x i))
    (fun i _ => posterior_absolutelyContinuous_posterior prior s (u i) z (x i))
    h.K_nonneg h.cap h.re_nonneg h.im_le h.mass_le h.kl_small

/-- **(a), first bound of `eq:interpolation-bounds`.** The centered log-partition function
`G(θς)` along the radial direction, with its derivative at `θ = 1` (the Euler sum
`∑ ς_i ∂_i G`), for the actual interpolation likelihood. -/
theorem posteriorInterpolation_actual_radial
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) (hσ₀ : 0 ≤ σ₀) :
    let μ := Channel.posterior prior s z
    let F := centeredRadialLogPartition μ t σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ)
    HasDerivAt F (deriv F 1) 1 ∧
      ‖F 1‖ + ‖deriv F 1‖ ≤ interpolationDiskCauchyConstant K σ₀ * (∑ i ∈ t, (σ i).re) *
        ∑ i ∈ t, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal :=
  centeredRadialLogPartition_cauchy_of_uniform_KL t σ (fun i => Channel.posterior prior (u i) (x i))
    (fun i _ => posterior_absolutelyContinuous_posterior prior s (u i) z (x i))
    h.K_nonneg hσ₀ h.cap h.re_nonneg h.im_le h.mass_le h.kl_small

/-- **(b).** Pointwise and measure domination of `H_ς` by a positive combination of the actual
posteriors: `|H_ς| ≤ 2 (1 - ς̄ + ∑ Re ς_i e^{ℓ_i})` with `e^{ℓ_i} = dν_{u_i,x_i}/dν_{s,z}`
almost everywhere, and the corresponding measure inequalities for `|H_ς| ν_{s,z}` and
`|H_ς|² ν_{s,z}`. -/
theorem posteriorInterpolation_actual_domination
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    let μ := Channel.posterior prior s z
    let H₀ := normalizedDensity μ (interpolationWeight t σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ))
    (∀ᵐ y ∂μ, ‖H₀ y‖ ≤ 2 * (1 - ∑ i ∈ t, (σ i).re + ∑ i ∈ t, (σ i).re *
        ((Channel.posterior prior (u i) (x i)).rnDeriv μ y).toReal) ∧
      ‖H₀ y‖ ^ 2 ≤ 4 * (1 - 2 * ∑ i ∈ t, (σ i).re + 2 * ∑ i ∈ t, (σ i).re *
        ((Channel.posterior prior (u i) (x i)).rnDeriv μ y).toReal)) ∧
    (positiveWeightMeasure μ (fun y => ‖H₀ y‖) ≤
      ENNReal.ofReal (2 * (1 - ∑ i ∈ t, (σ i).re)) • μ +
        ∑ i ∈ t, ENNReal.ofReal (2 * (σ i).re) • Channel.posterior prior (u i) (x i)) ∧
    (positiveWeightMeasure μ (fun y => ‖H₀ y‖ ^ 2) ≤
      ENNReal.ofReal (4 * (1 - 2 * ∑ i ∈ t, (σ i).re)) • μ +
        ∑ i ∈ t, ENNReal.ofReal (8 * (σ i).re) • Channel.posterior prior (u i) (x i)) := by
  intro μ H₀
  have hfinite := (interpolationUniformKLThreshold_discharge t
    (fun i => Channel.posterior prior (u i) (x i)) h.K_nonneg h.cap h.kl_small).1
  have hac := fun i (_ : i ∈ t) => posterior_absolutelyContinuous_posterior prior s (u i) z (x i)
  have hlogs := fun i (hi : i ∈ t) => integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnorm (i : κ) (hi : i ∈ t) := integral_exp_reverse_llr_eq_one
    (InformationTheory.klDiv_ne_top_iff.mp (hfinite i hi)).1 (hac i hi)
  have hmeas : ∀ i ∈ t, Measurable (llr (Channel.posterior prior (u i) (x i)) μ) :=
    fun i _ => measurable_llr _ _
  have hsum : (∑ i ∈ t, logIntegralDeficit μ (llr (Channel.posterior prior (u i) (x i)) μ)) =
      ∑ i ∈ t, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  have hsmall : interpolationPartitionConstant K * (∑ i ∈ t, (σ i).re) *
      (∑ i ∈ t, logIntegralDeficit μ (llr (Channel.posterior prior (u i) (x i)) μ)) ≤ 1 / 2 := by
    rw [hsum]
    exact interpolationUniformKLThreshold_partition_small t σ
      (fun i => Channel.posterior prior (u i) (x i)) h.K_nonneg h.cap h.re_nonneg h.mass_le h.kl_small
  have hcap : 2 * ∑ i ∈ t, (σ i).re ≤ 1 := by linarith [h.mass_le, h.cap]
  refine ⟨?_, ?_⟩
  · have hae : ∀ᵐ y ∂μ, ∀ i ∈ t, Real.exp (llr (Channel.posterior prior (u i) (x i)) μ y) =
        ((Channel.posterior prior (u i) (x i)).rnDeriv μ y).toReal :=
      (Filter.eventually_all_finset t).2 (fun i _ =>
        exp_reverse_llr_eq_rnDeriv (posterior_pair_absolutelyContinuous prior s (u i) z (x i)))
    filter_upwards [hae] with y hy
    have hp := normalized_interpolationWeight_domination t σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ) hmeas hlogs hnorm K h.K_nonneg
      h.re_nonneg h.im_le hcap hsmall y
    have hsumexp : ∑ i ∈ t, (σ i).re * Real.exp (llr (Channel.posterior prior (u i) (x i)) μ y) =
        ∑ i ∈ t, (σ i).re * ((Channel.posterior prior (u i) (x i)).rnDeriv μ y).toReal :=
      Finset.sum_congr rfl (fun i hi => by rw [hy i hi])
    rw [hsumexp] at hp
    exact hp
  · exact normalized_interpolation_measure_domination_of_uniform_KL t σ
      (fun i => Channel.posterior prior (u i) (x i)) hac h.K_nonneg h.cap h.re_nonneg h.im_le
      h.mass_le h.kl_small

/-- **(c).** The actual complex covariance of `Y_s = e^s X_0` under the normalized interpolation
likelihood is at most `30 L`, with `L` the bound on `|C_{u_i}(x_i)|_F` (including `i = 0`). -/
theorem posteriorInterpolation_actual_covariance
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    let μ := Channel.posterior prior s z
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (interpolationWeight t σ
        (fun i => llr (Channel.posterior prior (u i) (x i)) μ)))
      (fun y => Real.exp s • y)) ≤ 30 * L :=
  complex_interpolation_covariance_le_thirty_of_uniform_KL t σ
    (fun i => Channel.posterior prior (u i) (x i)) (fun y => Real.exp s • y)
    (measurable_signal s) (memLp_signal_posterior prior s s z)
    (fun i _ => memLp_signal_posterior prior s (u i) (x i)) h.L_nonneg h.cov_signal_start
    (fun _ hi => h.cov_signal_tested hi)
    (fun i _ => posterior_absolutelyContinuous_posterior prior s (u i) z (x i))
    h.K_nonneg h.cap h.re_nonneg h.im_le h.mass_le h.kl_small

end Interpolation

/-! ### Mean offset of a normalized likelihood -/

section MeanOffset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Mean offset by Cauchy--Schwarz.** For a probability `μ`, a centered square-integrable signal
`U`, and a complex density `H` with `H - 1 ∈ L²(μ)`, the weighted mean of `U` under `H` in each real
direction `v` satisfies
`|∑_k v_k E_μ[H U_k]|² ≤ ‖H - 1‖²_{L²(μ)} E_μ ⟨v,U⟩²`. -/
theorem sq_norm_complexWeightedMean_direction_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hH2 : MemLp (fun y => H y - 1) 2 μ) (hU : MemLp U 2 μ)
    (hcenter : ∫ y, U y ∂μ = 0) (v : EuclideanSpace ℝ ι) :
    ‖∑ k, (v k : ℂ) * complexWeightedMean μ H U k‖ ^ 2 ≤
      (∫ y, ‖H y - 1‖ ^ 2 ∂μ) * ∫ y, ⟪v, U y⟫ ^ 2 ∂μ := by
  have hH : MemLp H 2 μ :=
    MemLp.ae_eq (Filter.Eventually.of_forall fun y => by simp) (hH2.add (memLp_const (1 : ℂ)))
  have hcoord (k : ι) : MemLp (fun y => ((U y k : ℝ) : ℂ)) 2 μ :=
    (memLp_real_coordinate U hU k).ofReal
  have hfirst (k : ι) : Integrable (fun y => H y * ((U y k : ℝ) : ℂ)) μ :=
    hH.integrable_mul (hcoord k)
  have hg : MemLp (fun y => ⟪v, U y⟫) 2 μ := hU.const_inner v
  have hg' : MemLp (fun y => ((⟪v, U y⟫ : ℝ) : ℂ)) 2 μ := hg.ofReal
  have hpt (y : Ω) : H y * ((⟪v, U y⟫ : ℝ) : ℂ) = ∑ k, (v k : ℂ) * (H y * ((U y k : ℝ) : ℂ)) := by
    have : ((⟪v, U y⟫ : ℝ) : ℂ) = ∑ k, (v k : ℂ) * ((U y k : ℝ) : ℂ) := by
      simp [PiLp.inner_apply, Complex.ofReal_sum, mul_comm]
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hsum : ∑ k, (v k : ℂ) * complexWeightedMean μ H U k =
      ∫ y, H y * ((⟪v, U y⟫ : ℝ) : ℂ) ∂μ := by
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun k _ => (hfirst k).const_mul _)]
    simp only [integral_const_mul, complexWeightedMean]
  -- centering of the real direction
  have hgint : (∫ y, ⟪v, U y⟫ ∂μ) = 0 := by
    rw [integral_inner (hU.integrable (by norm_num)) v, hcenter, inner_zero_right]
  have hshift : ∫ y, H y * ((⟪v, U y⟫ : ℝ) : ℂ) ∂μ = ∫ y, (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ) ∂μ := by
    have hi1 : Integrable (fun y => (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ)) μ := hH2.integrable_mul hg'
    have hi2 : Integrable (fun y => ((⟪v, U y⟫ : ℝ) : ℂ)) μ := hg'.integrable (by norm_num)
    have : (fun y => H y * ((⟪v, U y⟫ : ℝ) : ℂ)) =
        fun y => (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ) + ((⟪v, U y⟫ : ℝ) : ℂ) := by
      funext y; ring
    rw [this, integral_add hi1 hi2, integral_complex_ofReal, hgint]
    simp
  rw [hsum, hshift]
  -- Cauchy--Schwarz
  have hf : MemLp (fun y => ‖H y - 1‖) 2 μ := hH2.norm
  have hgn : MemLp (fun y => ‖⟪v, U y⟫‖) 2 μ := hg.norm
  have hCS := Probability.integral_mul_sq_le_integral_sq_mul_integral_sq μ
    (fun y => ‖H y - 1‖) (fun y => ‖⟪v, U y⟫‖) hf hgn
  have hn := norm_integral_le_integral_norm (μ := μ) (fun y => (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ))
  have h1 : ‖∫ y, (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ) ∂μ‖ ≤
      ∫ y, ‖H y - 1‖ * ‖⟪v, U y⟫‖ ∂μ := by
    simpa only [norm_mul, Complex.norm_real] using hn
  have hnn : 0 ≤ ‖∫ y, (H y - 1) * ((⟪v, U y⟫ : ℝ) : ℂ) ∂μ‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ hnn h1 2
  refine hsq.trans (hCS.trans (le_of_eq ?_))
  simp only [Real.norm_eq_abs, sq_abs]

end MeanOffset

/-! ### Mean offsets of the actual posteriors -/

section ActualMeanOffset

variable {κ : Type*}

variable {prior}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {σ : κ → ℂ} {K σ₀ L : ℝ}

/-- **Mean offset of the interpolation likelihood.** For every real direction `v`, the weighted mean
of `U = Y_s - m_s` under `H_ς` satisfies
`|∑_k v_k E_μ[H_ς U_k]|² ≤ (4 C(K) ς̄ J) ‖v‖² L`. -/
theorem posteriorInterpolation_actual_meanOffset
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) (v : EuclideanSpace ℝ ι) :
    let μ := Channel.posterior prior s z
    ‖∑ k, (v k : ℂ) * complexWeightedMean μ (normalizedDensity μ (interpolationWeight t σ
        (fun i => llr (Channel.posterior prior (u i) (x i)) μ))) (Channel.posteriorFluctuation prior s z) k‖ ^ 2 ≤
      (4 * interpolationRemainderConstant K * (∑ i ∈ t, (σ i).re) *
        ∑ i ∈ t, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal) *
        (‖v‖ ^ 2 * L) := by
  intro μ
  obtain ⟨_, hH2, hL2⟩ := posteriorInterpolation_actual_L2 h
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 μ := by
    simpa only [Nat.cast_ofNat] using Channel.memLp_posteriorFluctuation prior s z 2
  have hcenter : ∫ y, Channel.posteriorFluctuation prior s z y ∂μ = 0 :=
    Channel.integral_posteriorFluctuation prior s z
  have h1 := sq_norm_complexWeightedMean_direction_le μ _ _ hH2 hU hcenter v
  have hgint : (∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ∂μ) = 0 := by
    rw [integral_inner (hU.integrable (by norm_num)) v, hcenter, inner_zero_right]
  have hvar : (∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ) ≤ ‖v‖ ^ 2 * L := by
    have hg : MemLp (fun y => ⟪v, Channel.posteriorFluctuation prior s z y⟫) 2 μ := hU.const_inner v
    have := variance_inner_le_centered_frobenius (μ := μ) (Channel.posteriorFluctuation prior s z) hU v
    rw [variance_eq_integral hg.aestronglyMeasurable.aemeasurable] at this
    simp only [integral_inner (hU.integrable (by norm_num)) v, hcenter, inner_zero_right,
      sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact sqrt_frobeniusSq_realCenteredSecondMoment_fluctuation_le prior le_rfl z z h.cov_start
  exact h1.trans (mul_le_mul hL2 hvar (integral_nonneg fun y => sq_nonneg _)
    ((integral_nonneg fun y => sq_nonneg _).trans hL2))

end ActualMeanOffset

/-! ### Exponential moments: elementary pointwise and moment lemmas -/

section ExpMomentElementary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise transfer of the statistic `Θ = |U|² + |r·U|` between centres. With
`U = v⁻¹ a + ζ` (`v ≥ 1`) and `r_s = r + w`,
`Θ(r_s, U) ≤ (5/2) Θ(r, a) + 2|ζ|² + |r_s·ζ| + |w|²/2`. -/
theorem eulerTiltStatistic_transfer_aux (r w a ζ : E) {v : ℝ} (hv : 1 ≤ v) :
    ‖v⁻¹ • a + ζ‖ ^ 2 + |⟪r + w, v⁻¹ • a + ζ⟫| ≤
      5 / 2 * (‖a‖ ^ 2 + |⟪r, a⟫|) + (2 * ‖ζ‖ ^ 2 + |⟪r + w, ζ⟫| + ‖w‖ ^ 2 / 2) := by
  have hv0 : 0 < v := by linarith
  have hvinv : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have hvinv0 : 0 ≤ v⁻¹ := inv_nonneg.mpr hv0.le
  have hb : ‖v⁻¹ • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvinv0]
    exact mul_le_of_le_one_left (norm_nonneg _) hvinv
  have h1 : ‖v⁻¹ • a + ζ‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
    have h := norm_add_le (v⁻¹ • a) ζ
    have h' : ‖v⁻¹ • a + ζ‖ ^ 2 ≤ (‖v⁻¹ • a‖ + ‖ζ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have hb2 : ‖v⁻¹ • a‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg (‖v⁻¹ • a‖ - ‖ζ‖)]
  have hsplit : ⟪r + w, v⁻¹ • a + ζ⟫ = ⟪r, v⁻¹ • a⟫ + ⟪w, v⁻¹ • a⟫ + ⟪r + w, ζ⟫ := by
    rw [inner_add_right, inner_add_left]
  have h2 : |⟪r, v⁻¹ • a⟫| ≤ |⟪r, a⟫| := by
    rw [inner_smul_right, abs_mul, abs_of_nonneg hvinv0]
    exact mul_le_of_le_one_left (abs_nonneg _) hvinv
  have h3 : |⟪w, v⁻¹ • a⟫| ≤ (‖w‖ ^ 2 + ‖a‖ ^ 2) / 2 := by
    have := abs_real_inner_le_norm w (v⁻¹ • a)
    nlinarith [sq_nonneg (‖w‖ - ‖a‖), norm_nonneg w, norm_nonneg a, norm_nonneg (v⁻¹ • a)]
  have h4 : |⟪r + w, v⁻¹ • a + ζ⟫| ≤ |⟪r, v⁻¹ • a⟫| + |⟪w, v⁻¹ • a⟫| + |⟪r + w, ζ⟫| := by
    rw [hsplit]
    have ha := abs_add_le (⟪r, v⁻¹ • a⟫ + ⟪w, v⁻¹ • a⟫) ⟪r + w, ζ⟫
    have hb := abs_add_le ⟪r, v⁻¹ • a⟫ ⟪w, v⁻¹ • a⟫
    linarith
  nlinarith [abs_nonneg ⟪r, a⟫]

end ExpMomentElementary

section ExpMomentMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The second moment bound `(D² + 4)·4/θ²` used for statistics with exponential moment
`E e^{θΘ} ≤ e^D`. -/
def expMomentSecond (θ D : ℝ) : ℝ := 4 * (D ^ 2 + 4) / θ ^ 2

theorem expMomentSecond_nonneg (θ D : ℝ) : 0 ≤ expMomentSecond θ D := by
  unfold expMomentSecond
  positivity

/-- **Polynomial moments from an exponential moment.** If `E e^{θΘ} ≤ e^D` for a non-negative
statistic then `E Θ² ≤ 4 (D² + 4)/θ²` (a threshold split at `2D/θ`, not a multiplication by
`e^D`). -/
theorem integral_sq_le_of_exp_moment (ν : Measure Ω) [IsProbabilityMeasure ν] {Θ : Ω → ℝ}
    (hΘm : Measurable Θ) (hΘ : ∀ y, 0 ≤ Θ y) {θ D : ℝ} (hθ : 0 < θ) (hD : 0 ≤ D)
    (hexp : Integrable (fun y => Real.exp (θ * Θ y)) ν)
    (hmom : (∫ y, Real.exp (θ * Θ y) ∂ν) ≤ Real.exp D) :
    Integrable (fun y => Θ y ^ 2) ν ∧ (∫ y, Θ y ^ 2 ∂ν) ≤ expMomentSecond θ D := by
  have ha : 0 < θ / 2 := by positivity
  have hexp' : Integrable (fun y => Real.exp ((0 + 2 * (θ / 2)) * Θ y)) ν := by
    simpa only [zero_add, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hexp
  have hmom' : (∫ y, Real.exp ((0 + 2 * (θ / 2)) * Θ y) ∂ν) ≤ Real.exp D := by
    simpa only [zero_add, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hmom
  refine ⟨?_, ?_⟩
  · have h := integrable_rpow_of_exponential hΘm hΘ (p := 2) (by norm_num) hθ hexp
    simpa only [Real.rpow_two] using h
  · have hR : 0 ≤ D / (θ / 2) := by positivity
    have h := integral_rpow_mul_exp_le_split hΘm hΘ (p := 2) (a := θ / 2) (b := 0)
      (R := D / (θ / 2)) (K := D) (by norm_num) ha le_rfl hR hexp' hmom'
    have hRa : θ / 2 * (D / (θ / 2)) = D := by field_simp
    simp only [zero_mul, Real.exp_zero, mul_one, Real.rpow_two, momentFactor, hRa, sub_self] at h
    refine h.trans (le_of_eq ?_)
    unfold expMomentSecond
    field_simp
    ring

end ExpMomentMoments

/-! ### Exponential moments of the actual posteriors and the common centre -/

section ActualExpMoment

variable {prior}

/-- The statistic `Θ = |U|² + |r·U|` of the exponential moment bound `eq:exp-moment` at the point
`(u,x)`: `U = Y_u - m_u(x)` is the normalized fluctuation and `r = x - m_u(x)` the denoising
residual. -/
def channelExpMomentStatistic (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  eulerTiltStatistic (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)

/-- The exponential moment bound `eq:exp-moment` at the point `(u,x)`, in the form
`E exp{θ (|Y_u - m_u(x)|² + |r_u(x)·(Y_u - m_u(x))|)} ≤ e^D` under the posterior `ν_{u,x}`. -/
def PosteriorExpMoment (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (x : EuclideanSpace ℝ ι) (θ D : ℝ) : Prop :=
  Integrable (fun y => Real.exp (θ * channelExpMomentStatistic prior u x y))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (θ * channelExpMomentStatistic prior u x y) ∂Channel.posterior prior u x) ≤
      Real.exp D

theorem measurable_posteriorFluctuation (u : ℝ) (x : EuclideanSpace ℝ ι) :
    Measurable (Channel.posteriorFluctuation prior u x) := by
  unfold Channel.posteriorFluctuation
  fun_prop

theorem measurable_channelExpMomentStatistic (u : ℝ) (x : EuclideanSpace ℝ ι) :
    Measurable (channelExpMomentStatistic prior u x) := by
  unfold channelExpMomentStatistic eulerTiltStatistic
  have hU := measurable_posteriorFluctuation (prior := prior) u x
  have hinner : Measurable (fun y => ⟪x - Channel.posteriorMean prior u x,
      Channel.posteriorFluctuation prior u x y⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hU
  exact (hU.norm.pow_const 2).add (continuous_abs.measurable.comp hinner)

theorem channelExpMomentStatistic_nonneg (u : ℝ) (x y : EuclideanSpace ℝ ι) :
    0 ≤ channelExpMomentStatistic prior u x y :=
  eulerTiltStatistic_nonneg _ _

/-- **Polynomial moments of the statistic at a tested point.** The exponential moment bound
`eq:exp-moment` gives `E Θ² ≤ 4 (D² + 4)/θ²` under `ν_{u,x}`. -/
theorem PosteriorExpMoment.integral_sq_le {u : ℝ} {x : EuclideanSpace ℝ ι} {θ D : ℝ}
    (h : PosteriorExpMoment prior u x θ D) (hθ : 0 < θ) (hD : 0 ≤ D) :
    Integrable (fun y => channelExpMomentStatistic prior u x y ^ 2) (Channel.posterior prior u x) ∧
    (∫ y, channelExpMomentStatistic prior u x y ^ 2 ∂Channel.posterior prior u x) ≤
      expMomentSecond θ D :=
  integral_sq_le_of_exp_moment _ (measurable_channelExpMomentStatistic u x)
    (channelExpMomentStatistic_nonneg u x) hθ hD h.1 h.2

end ActualExpMoment

section CommonCentre

variable {prior}

/-- The residual offset `r_s - r_{u}(x) = (z - m_s) - (x - m_u(x))` between the denoising residual at
the starting point and at the tested point. -/
def channelResidualOffset (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (z - Channel.posteriorMean prior s z) - (x - Channel.posteriorMean prior u x)

/-- `r_s - r_i = v_i ζ_i - Δ_i`, with `v_i = e^{u_i - s}` and the displacement
`Δ_i = x_i - z - (v_i - 1) m_s` (for exact scores, `x_i - Z^E(u_i)`). -/
theorem channelResidualOffset_eq (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ) (x : EuclideanSpace ℝ ι) :
    channelResidualOffset prior s z u x =
      Real.exp (u - s) • testedMeanOffset prior s z u x -
        channelPosteriorPairDisplacement prior s u z x := by
  have h : Real.exp (u - s) * Real.exp (s - u) = 1 := by rw [← Real.exp_add]; simp
  unfold channelResidualOffset testedMeanOffset channelPosteriorPairDisplacement
  rw [smul_sub, smul_smul, h, one_smul]
  module

/-- The centered fluctuation of the starting point in terms of the fluctuation of the tested point:
`Y_s - m_s = v_i⁻¹ (Y_{u_i} - m_{u_i}(x_i)) + ζ_i`. -/
theorem fluctuation_start_eq (s u : ℝ) (z x y : EuclideanSpace ℝ ι) :
    Channel.posteriorFluctuation prior s z y =
      Real.exp (s - u) • Channel.posteriorFluctuation prior u x y + testedMeanOffset prior s z u x := by
  rw [← signal_sub_mean_posterior prior s u x y]
  unfold Channel.posteriorFluctuation testedMeanOffset
  abel

/-- **Transfer of `eq:exp-moment` to the centre `(m_s, r_s)`** (the manuscript's
`eq:common-exp-moment`), with the offsets `ζ = ζ_i`, `r_s·ζ` and `w = r_s - r_i` explicit. If the
exponential moment bound holds at `(u,x)` with `θ`, `D` and `s ≤ u`, then under `ν_{u,x}` the
statistic `Θ_s = |Y_s - m_s|² + |r_s·(Y_s - m_s)|` has
`E exp{(2θ/5) Θ_s} ≤ exp(D + (2θ/5) (2|ζ|² + |r_s·ζ| + |w|²/2))`. -/
theorem PosteriorExpMoment.transfer {s u : ℝ} (hsu : s ≤ u) (z x : EuclideanSpace ℝ ι)
    {θ D : ℝ} (hθ : 0 < θ) (h : PosteriorExpMoment prior u x θ D) :
    Integrable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior u x) ∧
      (∫ y, Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y)
          ∂Channel.posterior prior u x) ≤
        Real.exp (D + 2 * θ / 5 * (2 * ‖testedMeanOffset prior s z u x‖ ^ 2 +
          |⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z u x⟫| +
          ‖channelResidualOffset prior s z u x‖ ^ 2 / 2)) := by
  set B : ℝ := 2 * ‖testedMeanOffset prior s z u x‖ ^ 2 +
    |⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z u x⟫| +
    ‖channelResidualOffset prior s z u x‖ ^ 2 / 2 with hB
  have hv : 1 ≤ Real.exp (u - s) := Real.one_le_exp (by linarith)
  have hvinv : (Real.exp (u - s))⁻¹ = Real.exp (s - u) := by
    rw [← Real.exp_neg]; congr 1; ring
  have hpoint (y : EuclideanSpace ℝ ι) :
      2 * θ / 5 * channelExpMomentStatistic prior s z y ≤
        θ * channelExpMomentStatistic prior u x y + 2 * θ / 5 * B := by
    have haux := eulerTiltStatistic_transfer_aux (x - Channel.posteriorMean prior u x)
      (channelResidualOffset prior s z u x) (Channel.posteriorFluctuation prior u x y)
      (testedMeanOffset prior s z u x) hv
    have hr : x - Channel.posteriorMean prior u x + channelResidualOffset prior s z u x =
        z - Channel.posteriorMean prior s z := by
      unfold channelResidualOffset; abel
    rw [hvinv, hr, ← fluctuation_start_eq] at haux
    have hΘ : channelExpMomentStatistic prior s z y ≤
        5 / 2 * channelExpMomentStatistic prior u x y + B := by
      unfold channelExpMomentStatistic eulerTiltStatistic
      exact haux
    nlinarith
  have hmeas : Measurable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y)) :=
    ((measurable_channelExpMomentStatistic (prior := prior) s z).const_mul _).exp
  have hbound : Integrable (fun y => Real.exp (2 * θ / 5 * B) *
      Real.exp (θ * channelExpMomentStatistic prior u x y)) (Channel.posterior prior u x) :=
    h.1.const_mul _
  have hle (y : EuclideanSpace ℝ ι) :
      Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y) ≤
        Real.exp (2 * θ / 5 * B) * Real.exp (θ * channelExpMomentStatistic prior u x y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hpoint y])
  have hint : Integrable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior u x) := by
    refine hbound.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hle y
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ y, Real.exp (2 * θ / 5 * B) *
        Real.exp (θ * channelExpMomentStatistic prior u x y) ∂Channel.posterior prior u x :=
      integral_mono hint hbound hle
    _ = Real.exp (2 * θ / 5 * B) * ∫ y, Real.exp (θ * channelExpMomentStatistic prior u x y)
        ∂Channel.posterior prior u x := integral_const_mul _ _
    _ ≤ Real.exp (2 * θ / 5 * B) * Real.exp D :=
      mul_le_mul_of_nonneg_left h.2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end CommonCentre

section ResidualOffset

variable {prior}
variable {κ : Type*}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L J : ℝ}

theorem one_le_expMomentSecond {θ D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    1 ≤ expMomentSecond θ D := by
  unfold expMomentSecond
  have h1 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  have h2 : 0 < θ ^ 2 := by positivity
  rw [le_div_iff₀ h2]
  nlinarith [sq_nonneg D]

/-- Pointwise bound behind the variance of `r_s·Y_s` under a tested posterior. -/
theorem sq_inner_add_le_of_statistic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ri w U : E) {W e : ℝ} (hW : ‖w‖ ≤ W) (he : e ^ 2 ≤ 1) :
    e ^ 2 * ⟪ri + w, U⟫ ^ 2 ≤
      (2 + W ^ 2) * (‖U‖ ^ 2 + |⟪ri, U⟫|) ^ 2 + W ^ 2 := by
  have h1 : |⟪ri, U⟫| ≤ ‖U‖ ^ 2 + |⟪ri, U⟫| := by nlinarith [sq_nonneg ‖U‖]
  have h2 : ‖U‖ ^ 2 ≤ ‖U‖ ^ 2 + |⟪ri, U⟫| := by nlinarith [abs_nonneg ⟪ri, U⟫]
  have h3 : ⟪w, U⟫ ^ 2 ≤ W ^ 2 * ‖U‖ ^ 2 := by
    calc ⟪w, U⟫ ^ 2 = |⟪w, U⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖w‖ * ‖U‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w U) 2
      _ = ‖w‖ ^ 2 * ‖U‖ ^ 2 := by ring
      _ ≤ W ^ 2 * ‖U‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hW 2) (sq_nonneg _)
  have h4 : ⟪ri, U⟫ ^ 2 ≤ (‖U‖ ^ 2 + |⟪ri, U⟫|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h5 : ⟪ri + w, U⟫ ^ 2 ≤ 2 * ⟪ri, U⟫ ^ 2 + 2 * ⟪w, U⟫ ^ 2 := by
    rw [inner_add_left]; nlinarith [sq_nonneg (⟪ri, U⟫ - ⟪w, U⟫)]
  have hΘ := h2.trans' (sq_nonneg ‖U‖)
  have hU2 : W ^ 2 * ‖U‖ ^ 2 ≤ W ^ 2 * (‖U‖ ^ 2 + |⟪ri, U⟫|) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hΘ1 : 2 * (‖U‖ ^ 2 + |⟪ri, U⟫|) ≤ 1 + (‖U‖ ^ 2 + |⟪ri, U⟫|) ^ 2 := by
    nlinarith [sq_nonneg ((‖U‖ ^ 2 + |⟪ri, U⟫|) - 1)]
  calc e ^ 2 * ⟪ri + w, U⟫ ^ 2 ≤ 1 * ⟪ri + w, U⟫ ^ 2 :=
        mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ 2 * (‖U‖ ^ 2 + |⟪ri, U⟫|) ^ 2 + 2 * (W ^ 2 * (‖U‖ ^ 2 + |⟪ri, U⟫|)) := by nlinarith
    _ ≤ _ := by nlinarith [sq_nonneg W]

/-- Variance of the scalar `r_s·Y_s` under the posterior at the starting point. -/
theorem variance_inner_signal_start_le (s : ℝ) (z : EuclideanSpace ℝ ι) {θ D : ℝ}
    (hθ : 0 < θ) (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D) :
    variance (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
        (Channel.posterior prior s z) ≤ expMomentSecond θ D := by
  have hg : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior s z) :=
    (memLp_signal_posterior prior s s z).const_inner _
  have hΘ0 := h0.integral_sq_le hθ hD
  have hcs := Probability.integral_sub_const_sq_eq_variance (Channel.posterior prior s z) _ hg
    (⟪z - Channel.posteriorMean prior s z, Channel.posteriorMean prior s z⟫)
  have hnn : 0 ≤ ((∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
      ∂Channel.posterior prior s z) -
      ⟪z - Channel.posteriorMean prior s z, Channel.posteriorMean prior s z⟫) ^ 2 := sq_nonneg _
  have hle : (∫ y, (⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
      ⟪z - Channel.posteriorMean prior s z, Channel.posteriorMean prior s z⟫) ^ 2
      ∂Channel.posterior prior s z) ≤ expMomentSecond θ D := by
    refine (integral_mono ((hg.sub (memLp_const _)).integrable_sq) hΘ0.1 (fun y => ?_)).trans hΘ0.2
    have hy : ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
        ⟪z - Channel.posteriorMean prior s z, Channel.posteriorMean prior s z⟫ =
        ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ := by
      rw [← inner_sub_right]; rfl
    have habs : |⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫| ≤
        channelExpMomentStatistic prior s z y := by
      unfold channelExpMomentStatistic eulerTiltStatistic
      nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior s z y‖]
    show (⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
      ⟪z - Channel.posteriorMean prior s z, Channel.posteriorMean prior s z⟫) ^ 2 ≤
      channelExpMomentStatistic prior s z y ^ 2
    rw [hy, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith

/-- Variance of the scalar `r_s·Y_s` under a tested posterior (`s ≤ u`), from the exponential
moment bound at the tested point and `|r_s - r_u(x)| ≤ W`. -/
theorem variance_inner_signal_tested_le {s u : ℝ} (hsu : s ≤ u) (z x : EuclideanSpace ℝ ι)
    {θ D W : ℝ} (hθ : 0 < θ) (hD : 0 ≤ D) (hexp : PosteriorExpMoment prior u x θ D)
    (hW : ‖channelResidualOffset prior s z u x‖ ≤ W) :
    variance (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
        (Channel.posterior prior u x) ≤ (2 + W ^ 2) * expMomentSecond θ D + W ^ 2 := by
  have hg : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior u x) := (memLp_signal_posterior prior s u x).const_inner _
  have hΘν := hexp.integral_sq_le hθ hD
  have hcs := Probability.integral_sub_const_sq_eq_variance (Channel.posterior prior u x) _ hg
    (⟪z - Channel.posteriorMean prior s z,
      Real.exp (s - u) • Channel.posteriorMean prior u x⟫)
  have hnn : 0 ≤ ((∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
      ∂Channel.posterior prior u x) -
      ⟪z - Channel.posteriorMean prior s z,
        Real.exp (s - u) • Channel.posteriorMean prior u x⟫) ^ 2 := sq_nonneg _
  have hbound : Integrable (fun y => (2 + W ^ 2) * channelExpMomentStatistic prior u x y ^ 2 + W ^ 2)
      (Channel.posterior prior u x) := (hΘν.1.const_mul _).add (integrable_const _)
  have he : Real.exp (s - u) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [hsu]))
  have hle : (∫ y, (⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
      ⟪z - Channel.posteriorMean prior s z, Real.exp (s - u) • Channel.posteriorMean prior u x⟫) ^ 2
      ∂Channel.posterior prior u x) ≤ (2 + W ^ 2) * expMomentSecond θ D + W ^ 2 := by
    refine (integral_mono ((hg.sub (memLp_const _)).integrable_sq) hbound (fun y => ?_)).trans ?_
    · have hy : ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
          ⟪z - Channel.posteriorMean prior s z, Real.exp (s - u) • Channel.posteriorMean prior u x⟫ =
          Real.exp (s - u) * ⟪(x - Channel.posteriorMean prior u x) +
            channelResidualOffset prior s z u x, Channel.posteriorFluctuation prior u x y⟫ := by
        have hr : x - Channel.posteriorMean prior u x + channelResidualOffset prior s z u x =
            z - Channel.posteriorMean prior s z := by
          unfold channelResidualOffset; abel
        rw [hr, ← inner_sub_right, signal_sub_mean_posterior, inner_smul_right]
      show (⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
          ⟪z - Channel.posteriorMean prior s z, Real.exp (s - u) • Channel.posteriorMean prior u x⟫) ^ 2 ≤
          (2 + W ^ 2) * channelExpMomentStatistic prior u x y ^ 2 + W ^ 2
      rw [hy, mul_pow]
      exact sq_inner_add_le_of_statistic _ _ _ hW he
    · rw [integral_add (hΘν.1.const_mul _) (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      nlinarith [hΘν.2, sq_nonneg W]
  linarith

/-- **The inner product of the residual with the mean offset** (the manuscript's
`|r_s·ζ_i| ≲_log d_1/√𝔏_2`, with explicit constants). The mean inequality `eq:mean-H` is applied
to the scalar `r_s·Y_s`, whose second moments under `ν_{s,z}` and `ν_{u_i,x_i}` come from the
exponential moment bound `eq:exp-moment` at the starting point and at the tested point, and from
the residual offset `|r_s - r_i| ≤ W`:
`(r_s·ζ_i)² ≤ 4 J M₂ (3 + 2W²)`, `M₂ = 4 (D² + 4)/θ²`. -/
theorem PosteriorTestedHyp.sq_inner_residual_meanOffset_le
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D) {i : κ} (hi : i ∈ t)
    (hexp : PosteriorExpMoment prior (u i) (x i) θ D) {W : ℝ}
    (hW : ‖channelResidualOffset prior s z (u i) (x i)‖ ≤ W) :
    ⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z (u i) (x i)⟫ ^ 2 ≤
      4 * J * expMomentSecond θ D * (3 + 2 * W ^ 2) := by
  have hM1 : 1 ≤ expMomentSecond θ D := one_le_expMomentSecond hθ hθ1
  have hgμ : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior s z) := (memLp_signal_posterior prior s s z).const_inner _
  have hgν : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior (u i) (x i)) :=
    (memLp_signal_posterior prior s (u i) (x i)).const_inner _
  have hfin := klDiv_posterior_tested_ne_top prior s z u x i
  have hHk : squaredHellinger (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) ≤
      (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))).toReal :=
    squaredHellinger_le_finite_klDiv (posterior_absolutelyContinuous_posterior prior s (u i) z (x i)) hfin
  have hHJ := hHk.trans (h.klDiv_toReal_le hi)
  have hH2 := hHJ.trans h.J_le_half
  have hmean := SqrtDiffusion.mean_sub_sq_le_four_hellinger_mul_variance_add
    (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) _ hgμ hgν hH2
  have hdiff : (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
        ∂Channel.posterior prior s z) -
      (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ ∂Channel.posterior prior (u i) (x i)) =
      -⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z (u i) (x i)⟫ := by
    have hiμ := (memLp_signal_posterior prior s s z).integrable (by norm_num)
    have hiν := (memLp_signal_posterior prior s (u i) (x i)).integrable (by norm_num)
    rw [integral_inner hiμ, integral_inner hiν, testedMeanOffset_eq, ← inner_sub_right,
      ← inner_neg_right]
    congr 1
    abel
  rw [hdiff, abs_neg, sq_abs] at hmean
  have hvμ := variance_inner_signal_start_le s z hθ hD h0
  have hvν := variance_inner_signal_tested_le (h.time_ge i hi) z (x i) hθ hD hexp hW
  have hvnn := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior s z)
  have hvnn' := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior (u i) (x i))
  have hHnn := squaredHellinger_nonneg (Channel.posterior prior s z)
    (Channel.posterior prior (u i) (x i))
  have hJ := h.J_nonneg
  calc _ ≤ _ := hmean
    _ ≤ 4 * J * (expMomentSecond θ D + ((2 + W ^ 2) * expMomentSecond θ D + W ^ 2)) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ ≤ 4 * J * expMomentSecond θ D * (3 + 2 * W ^ 2) := by
        have hW2 : W ^ 2 ≤ W ^ 2 * expMomentSecond θ D := by nlinarith [sq_nonneg W]
        nlinarith [mul_nonneg hJ (sq_nonneg W)]

/-- The exponential moment bound `eq:exp-moment` weakens to a smaller exponent: `θ' ≤ θ`. -/
theorem PosteriorExpMoment.mono {u : ℝ} {x : EuclideanSpace ℝ ι} {θ θ' D : ℝ}
    (h : PosteriorExpMoment prior u x θ D) (hle : θ' ≤ θ) :
    PosteriorExpMoment prior u x θ' D := by
  have hle' (y : EuclideanSpace ℝ ι) : Real.exp (θ' * channelExpMomentStatistic prior u x y) ≤
      Real.exp (θ * channelExpMomentStatistic prior u x y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (channelExpMomentStatistic_nonneg u x y))
  have hmeas : Measurable (fun y => Real.exp (θ' * channelExpMomentStatistic prior u x y)) :=
    ((measurable_channelExpMomentStatistic (prior := prior) u x).const_mul _).exp
  have hint : Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior u x y))
      (Channel.posterior prior u x) := by
    refine h.1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hle' y
  exact ⟨hint, (integral_mono hint h.1 hle').trans h.2⟩

/-- The width bound `W = V √(8 J L) + δ` for the residual offset `|r_s - r_i|`, with
`v_i ≤ V` and the displacement `|Δ_i| ≤ δ`. -/
def commonCentreWidth (J L V δ : ℝ) : ℝ := V * Real.sqrt (8 * J * L) + δ

/-- The total offset bound `B = 16 J L + √(4 J M₂ (3 + 2W²)) + W²/2` entering the common centre
exponential moment bound. -/
def commonCentreOffset (J L θ D W : ℝ) : ℝ :=
  16 * J * L + Real.sqrt (4 * J * expMomentSecond θ D * (3 + 2 * W ^ 2)) + W ^ 2 / 2

theorem commonCentreOffset_nonneg {J L θ D W : ℝ} (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    0 ≤ commonCentreOffset J L θ D W := by
  unfold commonCentreOffset
  have := Real.sqrt_nonneg (4 * J * expMomentSecond θ D * (3 + 2 * W ^ 2))
  positivity

/-- **`eq:exp-moment` at the tested points implies `eq:common-exp-moment`.** Assume the covariance
and KL hypotheses of `PosteriorTestedHyp` (so `J ≤ 1/2`, `|C_{u_i}(x_i)|_F ≤ L`), the exponential
moment bound `eq:exp-moment` with `θ ∈ (0,1]`, `D ≥ 0` at the starting point and at the tested
point `(u_i,x_i)`, the scale factor bound `e^{u_i - s} ≤ V`, and the displacement bound
`|x_i - z - (e^{u_i - s} - 1) m_s| ≤ δ` (for exact scores, `|x_i - Z^E(u_i)| ≤ δ`). Then under the
tested posterior `ν_{u_i,x_i}` the statistic `Θ_s = |Y_s - m_s|² + |r_s·(Y_s - m_s)|` with the
centre `m_s` and residual `r_s` of the starting point satisfies
`E exp{(2θ/5) Θ_s} ≤ exp(D + (2θ/5) B)`, `B = commonCentreOffset J L θ D W`,
`W = commonCentreWidth J L V δ`. -/
theorem PosteriorTestedHyp.common_exp_moment
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D V δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D) {i : κ} (hi : i ∈ t)
    (hexp : PosteriorExpMoment prior (u i) (x i) θ D)
    (hV : Real.exp (u i - s) ≤ V)
    (hδ : ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ) :
    Integrable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y)
          ∂Channel.posterior prior (u i) (x i)) ≤
        Real.exp (D + 2 * θ / 5 * commonCentreOffset J L θ D (commonCentreWidth J L V δ)) := by
  have htr := hexp.transfer (h.time_ge i hi) z (x i) hθ (prior := prior)
  refine ⟨htr.1, htr.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hL := h.L_nonneg
  have hJ := h.J_nonneg
  set ζ := testedMeanOffset prior s z (u i) (x i) with hζ
  set w := channelResidualOffset prior s z (u i) (x i) with hw
  have hζ2 : ‖ζ‖ ^ 2 ≤ 8 * J * L := h.norm_sq_meanOffset_le_J hi
  have hζn : ‖ζ‖ ≤ Real.sqrt (8 * J * L) := Real.le_sqrt_of_sq_le hζ2
  have hvpos : 0 ≤ Real.exp (u i - s) := (Real.exp_pos _).le
  have hwn : ‖w‖ ≤ commonCentreWidth J L V δ := by
    have : w = Real.exp (u i - s) • ζ - channelPosteriorPairDisplacement prior s (u i) z (x i) :=
      channelResidualOffset_eq s z (u i) (x i)
    calc ‖w‖ ≤ ‖Real.exp (u i - s) • ζ‖ + ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ := by
          rw [this]; exact norm_sub_le _ _
      _ ≤ V * Real.sqrt (8 * J * L) + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvpos]
          exact add_le_add (mul_le_mul hV hζn (norm_nonneg _) ((Real.exp_pos _).le.trans hV)) hδ
      _ = _ := rfl
  have hr := h.sq_inner_residual_meanOffset_le hθ hθ1 hD h0 hi hexp hwn
  have habs : |⟪z - Channel.posteriorMean prior s z, ζ⟫| ≤
      Real.sqrt (4 * J * expMomentSecond θ D * (3 + 2 * commonCentreWidth J L V δ ^ 2)) :=
    Real.abs_le_sqrt hr
  have hwsq : ‖w‖ ^ 2 ≤ commonCentreWidth J L V δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hwn 2
  have hB : 2 * ‖ζ‖ ^ 2 + |⟪z - Channel.posteriorMean prior s z, ζ⟫| + ‖w‖ ^ 2 / 2 ≤
      commonCentreOffset J L θ D (commonCentreWidth J L V δ) := by
    unfold commonCentreOffset
    linarith
  have hc : 0 ≤ 2 * θ / 5 := by positivity
  have := mul_le_mul_of_nonneg_left hB hc
  linarith

/-- **The common centre family.** With the hypotheses of `PosteriorTestedHyp.common_exp_moment` at
every tested point, the exponential moment bound with the common centre `m_s` and residual `r_s`
holds, with the same exponent `θ' = 2θ/5` and bound `exp D'`, `D' = D + θ' B`, under the posterior
`ν_{s,z}` and under every tested posterior `ν_{u_i,x_i}`. -/
theorem PosteriorTestedHyp.common_exp_moment_family
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D V δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D)
    (hexp : ∀ i ∈ t, PosteriorExpMoment prior (u i) (x i) θ D)
    (hV : ∀ i ∈ t, Real.exp (u i - s) ≤ V)
    (hδ : ∀ i ∈ t, ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ) :
    let θ' := 2 * θ / 5
    let D' := D + θ' * commonCentreOffset J L θ D (commonCentreWidth J L V δ)
    (Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior s z) ∧
      (∫ y, Real.exp (θ' * channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
        Real.exp D') ∧
    ∀ i ∈ t, Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (θ' * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior (u i) (x i)) ≤ Real.exp D' := by
  intro θ' D'
  refine ⟨?_, fun i hi => h.common_exp_moment hθ hθ1 hD h0 hi (hexp i hi) (hV i hi) (hδ i hi)⟩
  have hm := h0.mono (θ' := θ') (by simp only [θ']; linarith)
  refine ⟨hm.1, hm.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hB := commonCentreOffset_nonneg (θ := θ) (D := D) (W := commonCentreWidth J L V δ)
    h.J_nonneg h.L_nonneg
  have : 0 ≤ θ' := by simp only [θ']; positivity
  simp only [D']
  nlinarith [mul_nonneg this hB]

end ResidualOffset

/-! ### Complements: almost-everywhere congruence and fluctuation integrability -/

section Complements

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype ι] in
theorem complexWeightedMean_congr_ae {w w' : Ω → ℂ} (h : w =ᵐ[μ] w')
    (U : Ω → EuclideanSpace ℝ ι) : complexWeightedMean μ w U = complexWeightedMean μ w' U := by
  funext i
  unfold complexWeightedMean
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

omit [Fintype ι] in
theorem complexCenteredSecondMoment_congr_ae {w w' : Ω → ℂ} (h : w =ᵐ[μ] w')
    (U : Ω → EuclideanSpace ℝ ι) :
    complexCenteredSecondMoment μ w U = complexCenteredSecondMoment μ w' U := by
  funext i j
  unfold complexCenteredSecondMoment
  rw [complexWeightedMean_congr_ae h U]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

end Complements

section ComplementsPosterior

variable {κ : Type*}
variable {prior}
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {σ : κ → ℂ} {K σ₀ L : ℝ}

/-- The centered fluctuation `U = Y_s - m_s` of the starting point is square integrable under every
posterior (no prior moment is needed). -/
theorem memLp_posteriorFluctuation_posterior (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℝ)
    (x : EuclideanSpace ℝ ι) :
    MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior u x) := by
  have h := (memLp_signal_posterior prior s u x).sub (memLp_const (Channel.posteriorMean prior s z))
  exact h

/-- Wrapper: the mean offset bound `eq:mean-H` under the interpolation hypotheses. -/
theorem PosteriorInterpolationHyp.norm_sq_meanOffset_le
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) {i : κ} (hi : i ∈ t) :
    ‖testedMeanOffset prior s z (u i) (x i)‖ ^ 2 ≤
      8 * (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))).toReal * L :=
  h.tested.norm_sq_meanOffset_le hi

/-- **(c) in natural-parameter form.** The covariance bound `30 L` also holds for the normalized
exponential of `∑ σ_i f_i` (the Euler exponents), which equals `H_ς` almost everywhere. -/
theorem posteriorInterpolation_actual_covariance_natural
    (h : PosteriorInterpolationHyp prior s z t u x σ K σ₀ L) :
    complexFrobeniusNorm (complexCenteredSecondMoment (Channel.posterior prior s z)
      (normalizedDensity (Channel.posterior prior s z) (fun y => Complex.exp
        (∑ i ∈ t, σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ))))
      (fun y => Real.exp s • y)) ≤ 30 * L := by
  have h1 : complexFrobeniusNorm (complexCenteredSecondMoment (Channel.posterior prior s z)
      (normalizedDensity (Channel.posterior prior s z) (interpolationWeight t σ
        (fun i => llr (Channel.posterior prior (u i) (x i)) (Channel.posterior prior s z))))
      (fun y => Real.exp s • y)) ≤ 30 * L := posteriorInterpolation_actual_covariance h
  rw [complexCenteredSecondMoment_congr_ae
    (normalizedDensity_interpolationWeight_posterior_ae prior t σ u x s z)] at h1
  exact h1

end ComplementsPosterior
