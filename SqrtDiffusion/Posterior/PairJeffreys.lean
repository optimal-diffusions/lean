import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Channel.CovarianceDerivative
import SqrtDiffusion.Channel.TimeContinuity
import SqrtDiffusion.Probability.Jeffreys

/-! # Jeffreys divergence between two actual Gaussian-channel posteriors

The first part proves the exponential-family formula (`eq:jeffreys-expfam`) for the actual
posteriors `Channel.posterior prior s z` and `Channel.posterior prior u x` of one prior.
No hypothesis on the prior is needed: every polynomial moment of every posterior is finite
because of the Gaussian weight, and both KL divergences are finite
(`klDiv_posterior_pair_ne_top`).

The second part proves the real-time trace identity (`eq:trace-identity`) for a family
`z ↦ Z z` that is differentiable at the starting point `z`.  It needs `Dm_u = C_u`
(`Channel.hasFDerivAt_posteriorMean`), hence a prior with finite second moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Second moments of the signal under a posterior -/

/-- Second moment of the shifted signal `e^t X₀ - c` under the actual posterior at `(u, x)`. -/
theorem integral_norm_sq_signal_sub (t u : ℝ) (x c : EuclideanSpace ℝ ι) :
    (∫ y, ‖Real.exp t • y - c‖ ^ 2 ∂Channel.posterior prior u x) =
      Real.exp (t - u) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior u x) +
        ‖Real.exp (t - u) • Channel.posteriorMean prior u x - c‖ ^ 2 := by
  set δ : EuclideanSpace ℝ ι := Real.exp (t - u) • Channel.posteriorMean prior u x - c with hδ
  have hU : MemLp (Channel.posteriorFluctuation prior u x) 2 (Channel.posterior prior u x) :=
    Channel.memLp_posteriorFluctuation prior u x 2
  have hi := hU.integrable (by norm_num)
  have hsplit (y : EuclideanSpace ℝ ι) : Real.exp t • y - c =
      Real.exp (t - u) • Channel.posteriorFluctuation prior u x y + δ := by
    unfold Channel.posteriorFluctuation
    rw [hδ, smul_sub, smul_smul, ← Real.exp_add]
    simp only [sub_add_cancel]
    abel
  simp_rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm δ]
  have h1 : Integrable (fun y => Real.exp (t - u) ^ 2 *
      ‖Channel.posteriorFluctuation prior u x y‖ ^ 2) (Channel.posterior prior u x) :=
    hU.integrable_norm_pow'.const_mul _
  have h2 : Integrable (fun y => 2 * (Real.exp (t - u) *
      ⟪δ, Channel.posteriorFluctuation prior u x y⟫)) (Channel.posterior prior u x) :=
    ((hi.const_inner δ).const_mul _).const_mul _
  rw [integral_add (f := fun y => Real.exp (t - u) ^ 2 *
      ‖Channel.posteriorFluctuation prior u x y‖ ^ 2 + 2 * (Real.exp (t - u) *
      ⟪δ, Channel.posteriorFluctuation prior u x y⟫)) (g := fun _ => ‖δ‖ ^ 2)
      (h1.add h2) (integrable_const _),
    integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inner hi, Channel.integral_posteriorFluctuation,
    Channel.integral_posteriorFluctuation_norm_sq]
  simp

/-- The first moment of `e^σ X₀` under `ν_{u,x}`. -/
theorem integral_signal (σ u : ℝ) (x : EuclideanSpace ℝ ι) :
    (∫ y, Real.exp σ • y ∂Channel.posterior prior u x) =
      Real.exp (σ - u) • Channel.posteriorMean prior u x := by
  rw [integral_smul, Channel.posteriorMean_eq_smul_integral, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- Mean of the Euler tilt exponent under an arbitrary actual posterior. -/
theorem integral_channelEulerTiltExponent_posterior (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι)
    (t : ℝ) (w : EuclideanSpace ℝ ι) :
    (∫ y, channelEulerTiltExponent prior s τ z Δ y ∂Channel.posterior prior t w) =
      ⟪(Real.exp τ - 1) • (z - Channel.posteriorMean prior s z) + Real.exp τ • Δ,
          Real.exp (s - t) • Channel.posteriorMean prior t w - Channel.posteriorMean prior s z⟫ -
        (Real.exp τ ^ 2 - 1) / 2 *
          (Real.exp (s - t) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior t w) +
            ‖Real.exp (s - t) • Channel.posteriorMean prior t w -
              Channel.posteriorMean prior s z‖ ^ 2) := by
  have hU : MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior t w) :=
    ((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp s)).sub (memLp_const _)
  have hi := hU.integrable (by norm_num)
  have hi2 := hU.integrable_norm_pow'
  unfold channelEulerTiltExponent channelEulerExponent
  have hn := integral_norm_sq_signal_sub prior s t w (Channel.posteriorMean prior s z)
  have hm := integral_posteriorFluctuation_other prior t s w z
  rw [integral_sub (hi.const_inner _) ((hi2.const_mul _).div_const 2), integral_inner hi,
    integral_div, integral_const_mul]
  have hn' : (∫ y, ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ∂Channel.posterior prior t w) =
      Real.exp (s - t) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior t w) +
        ‖Real.exp (s - t) • Channel.posteriorMean prior t w - Channel.posteriorMean prior s z‖ ^ 2 :=
    hn
  rw [hm, hn']
  ring

/-- **Exponential-family formula for the Jeffreys divergence of two posteriors**
(`eq:jeffreys-expfam`, written without natural parameters).  With `v = e^{u-s}`,
`m_s = posteriorMean s z`, `m_u = posteriorMean u x` (normalized means of `e^s X₀`, `e^u X₀`)
and `C_s`, `C_u` the corresponding normalized posterior covariances,
`J(ν_{s,z}, ν_{u,x}) = (z - v x)·(m_s - v⁻¹ m_u)
   + (v² - 1)/2 · (|m_s|² + tr C_s - v⁻²(|m_u|² + tr C_u))`.
There is no integrability or moment hypothesis: all quantities are finite by the Gaussian weight. -/
theorem toReal_jeffreysDiv_posterior_pair (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal =
      ⟪z - Real.exp (u - s) • x,
          Channel.posteriorMean prior s z - Real.exp (s - u) • Channel.posteriorMean prior u x⟫ +
        (Real.exp (u - s) ^ 2 - 1) / 2 *
          (‖Channel.posteriorMean prior s z‖ ^ 2 +
            Channel.operatorTrace (Channel.posteriorCovariance prior s z) -
            Real.exp (s - u) ^ 2 * (‖Channel.posteriorMean prior u x‖ ^ 2 +
              Channel.operatorTrace (Channel.posteriorCovariance prior u x))) := by
  set Δ := channelPosteriorPairDisplacement prior s u z x with hΔ
  set g := channelEulerTiltExponent prior s (u - s) z Δ with hg
  set A := Real.log (∫ y, Real.exp (g y) ∂Channel.posterior prior s z) with hA
  have hllr : llr (Channel.posterior prior s z) (Channel.posterior prior u x) =ᵐ[
      Channel.posterior prior s z] fun y => -g y + A := llr_posterior_pair prior s u z x
  have hllrQ := (posterior_pair_absolutelyContinuous prior u s x z).ae_eq hllr
  have hInt (t : ℝ) (w : EuclideanSpace ℝ ι) :
      (∫ y, -g y + A ∂Channel.posterior prior t w) =
        -(∫ y, g y ∂Channel.posterior prior t w) + A := by
    rw [integral_add (f := fun y => -g y) (g := fun _ => A)
      (integrable_channelEulerTiltExponent_posterior prior s (u - s) t z Δ w).neg
      (integrable_const A), integral_neg]
    simp
  have hJ : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u x) ≠ ∞ :=
    (jeffreysDiv_ne_top_iff _ _).mpr
      ⟨klDiv_posterior_pair_ne_top prior s u z x, klDiv_posterior_pair_ne_top prior u s x z⟩
  rw [toReal_jeffreysDiv_eq_integral_llr_sub _ _ hJ, integral_congr_ae hllr,
    integral_congr_ae hllrQ, hInt, hInt, hg, integral_channelEulerTiltExponent_posterior,
    integral_channelEulerTiltExponent_posterior]
  have hw : Real.exp (s - u) = (Real.exp (u - s))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hv : Real.exp (u - s) ≠ 0 := (Real.exp_pos _).ne'
  have hΔ' : Δ = x - z - (Real.exp (u - s) - 1) • Channel.posteriorMean prior s z := rfl
  rw [hΔ', hw]
  generalize Real.exp (u - s) = v at hv ⊢
  generalize Channel.posteriorMean prior s z = M
  generalize Channel.posteriorMean prior u x = N
  simp only [sub_self, Real.exp_zero, one_smul, zero_sub, norm_zero, inner_zero_right, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, one_mul]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
    RCLike.conj_to_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_self_eq_norm_sq, inv_pow]
  rw [real_inner_comm M N, real_inner_comm M z, real_inner_comm M x]
  field_simp
  ring

/-! ### The formula in natural-parameter form

Fix a reference time `σ` (the manuscript's starting time `s`).  Then
`ν_{u,x}(dx₀) ∝ exp⟪ϑ_σ(u,x), S(e^σ x₀)⟫ π(dx₀)` with `ϑ_σ(u,x) = (e^{u-σ} x, e^{2(u-σ)})` and
`S(y) = (y, -|y|²/2)`. -/

/-- Natural parameter `ϑ_σ(u,x) = (e^{u-σ}x, e^{2(u-σ)})` relative to the reference time `σ`. -/
def posteriorNaturalParameter (σ u : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × ℝ :=
  (Real.exp (u - σ) • x, Real.exp (2 * (u - σ)))

/-- The actual expectation `E_{ν_{u,x}} S(e^σ X₀)` of the sufficient statistic
`S(y) = (y, -|y|²/2)`. -/
def posteriorSufficientMean (σ u : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × ℝ :=
  (∫ y, Real.exp σ • y ∂Channel.posterior prior u x,
    ∫ y, -‖Real.exp σ • y‖ ^ 2 / 2 ∂Channel.posterior prior u x)

theorem posteriorSufficientMean_fst (σ u : ℝ) (x : EuclideanSpace ℝ ι) :
    (posteriorSufficientMean prior σ u x).1 =
      Real.exp (σ - u) • Channel.posteriorMean prior u x :=
  integral_signal prior σ u x

theorem posteriorSufficientMean_snd (σ u : ℝ) (x : EuclideanSpace ℝ ι) :
    (posteriorSufficientMean prior σ u x).2 =
      -(Real.exp (σ - u) ^ 2 * (‖Channel.posteriorMean prior u x‖ ^ 2 +
        Channel.operatorTrace (Channel.posteriorCovariance prior u x))) / 2 := by
  have h := integral_norm_sq_signal_sub prior σ u x 0
  simp only [sub_zero] at h
  change (∫ y, -‖Real.exp σ • y‖ ^ 2 / 2 ∂Channel.posterior prior u x) = _
  rw [integral_div, integral_neg, h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **`eq:jeffreys-expfam`.**  For every reference time `σ` and every pair of posteriors of one
prior, `J(ν_{s,z}, ν_{u,x}) = ⟪ϑ(s,z) - ϑ(u,x), E_{ν_{s,z}} S - E_{ν_{u,x}} S⟫`, the pairing of
`E × ℝ` being `⟪a, y⟫ + b c`.  No hypothesis on the prior. -/
theorem toReal_jeffreysDiv_posterior_expFamily (σ s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal =
      ⟪(posteriorNaturalParameter σ s z).1 - (posteriorNaturalParameter σ u x).1,
          (posteriorSufficientMean prior σ s z).1 - (posteriorSufficientMean prior σ u x).1⟫ +
        ((posteriorNaturalParameter σ s z).2 - (posteriorNaturalParameter σ u x).2) *
          ((posteriorSufficientMean prior σ s z).2 - (posteriorSufficientMean prior σ u x).2) := by
  rw [toReal_jeffreysDiv_posterior_pair, posteriorSufficientMean_fst, posteriorSufficientMean_fst,
    posteriorSufficientMean_snd, posteriorSufficientMean_snd]
  unfold posteriorNaturalParameter
  have e2 (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have ha : Real.exp (s - σ) ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp (u - σ) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (u - s) = Real.exp (u - σ) / Real.exp (s - σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h2 : Real.exp (s - u) = Real.exp (s - σ) / Real.exp (u - σ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h3 : Real.exp (σ - s) = (Real.exp (s - σ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h4 : Real.exp (σ - u) = (Real.exp (u - σ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e2, e2, h1, h2, h3, h4]
  generalize Real.exp (s - σ) = a at ha ⊢
  generalize Real.exp (u - σ) = b at hb ⊢
  generalize Channel.posteriorMean prior s z = M
  generalize Channel.posteriorMean prior u x = N
  generalize Channel.operatorTrace (Channel.posteriorCovariance prior s z) = ts
  generalize Channel.operatorTrace (Channel.posteriorCovariance prior u x) = tu
  simp only [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
    RCLike.conj_to_real]
  field_simp
  ring

/-! ### Real-time trace identity -/

/-- The mean offset `ζ_u(z) = m_u(Z(z)) - e^{u-s} m_s(z)` of a family `z ↦ Z z` of observations at
time `u`, relative to the Euler rescaling of the starting point `(s,z)`. -/
def channelMeanOffset (s u : ℝ) (Z : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Channel.posteriorMean prior u (Z w) - Real.exp (u - s) • Channel.posteriorMean prior s w

/-- `D_z ζ_u = C_u(Z) D_zZ - v C_s` (chain rule with `D m_u = C_u`). -/
theorem hasFDerivAt_channelMeanOffset (hμ : MemLp id 2 prior) (s u : ℝ)
    {Z : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {DZ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {z : EuclideanSpace ℝ ι}
    (hZ : HasFDerivAt Z DZ z) :
    HasFDerivAt (channelMeanOffset prior s u Z)
      ((Channel.posteriorCovariance prior u (Z z)).comp DZ -
        Real.exp (u - s) • Channel.posteriorCovariance prior s z) z :=
  ((Channel.hasFDerivAt_posteriorMean prior hμ u (Z z)).comp z hZ).sub
    ((Channel.hasFDerivAt_posteriorMean prior hμ s z).const_smul (Real.exp (u - s)))

/-- `tr D_zζ_u = tr[C_u D_zZ] - v tr C_s`. -/
theorem trace_fderiv_channelMeanOffset (hμ : MemLp id 2 prior) (s u : ℝ)
    {Z : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {z : EuclideanSpace ℝ ι}
    (hZ : DifferentiableAt ℝ Z z) :
    Channel.operatorTrace (fderiv ℝ (channelMeanOffset prior s u Z) z) =
      Channel.operatorTrace ((Channel.posteriorCovariance prior u (Z z)).comp (fderiv ℝ Z z)) -
        Real.exp (u - s) * Channel.operatorTrace (Channel.posteriorCovariance prior s z) := by
  rw [(hasFDerivAt_channelMeanOffset prior hμ s u hZ.hasFDerivAt).fderiv, map_sub, map_smul,
    smul_eq_mul]

/-- **`eq:trace-identity` (real time).**  Let `Z` be differentiable at the starting point `z` and
`u ≠ s` (the manuscript takes `u > s`), `v = e^{u-s}`, `Δ = Z z - z - (v-1) m_s(z)` (the
displacement from the Euler point), `ζ = m_u(Z z) - v m_s(z)`, `r_s = z - m_s(z)`,
`C_u = C_u(Z z)`, `C_s = C_s(z)`.  Then
`r_s·ζ - tr D_zζ = v/(v-1) J(ν_{s,z}, ν_{u,Z z}) + (v+1)/(2v) |ζ|² - v/(v-1) Δ·ζ
   - (v-1)/(2v) (tr C_u + v² tr C_s) - tr[C_u (D_zZ - I)]`.
The only hypotheses are `MemLp id 2 prior` (needed for `D m_u = C_u`, T2) and differentiability of
`Z` at `z`. -/
theorem trace_identity (hμ : MemLp id 2 prior) (s u : ℝ) (hus : u ≠ s)
    (Z : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (hZ : DifferentiableAt ℝ Z z) :
    ⟪z - Channel.posteriorMean prior s z, channelMeanOffset prior s u Z z⟫ -
        Channel.operatorTrace (fderiv ℝ (channelMeanOffset prior s u Z) z) =
      Real.exp (u - s) / (Real.exp (u - s) - 1) *
          (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u (Z z))).toReal +
        (Real.exp (u - s) + 1) / (2 * Real.exp (u - s)) * ‖channelMeanOffset prior s u Z z‖ ^ 2 -
        Real.exp (u - s) / (Real.exp (u - s) - 1) *
          ⟪channelPosteriorPairDisplacement prior s u z (Z z), channelMeanOffset prior s u Z z⟫ -
        (Real.exp (u - s) - 1) / (2 * Real.exp (u - s)) *
          (Channel.operatorTrace (Channel.posteriorCovariance prior u (Z z)) +
            Real.exp (u - s) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z)) -
        Channel.operatorTrace ((Channel.posteriorCovariance prior u (Z z)).comp
          (fderiv ℝ Z z - ContinuousLinearMap.id ℝ _)) := by
  rw [trace_fderiv_channelMeanOffset prior hμ s u hZ, toReal_jeffreysDiv_posterior_pair]
  have hv1 : Real.exp (u - s) - 1 ≠ 0 := by
    intro h
    have : Real.exp (u - s) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at this
    exact hus (by linarith)
  have hw : Real.exp (s - u) = (Real.exp (u - s))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hv : Real.exp (u - s) ≠ 0 := (Real.exp_pos _).ne'
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, map_sub]
  unfold channelMeanOffset channelPosteriorPairDisplacement
  rw [hw]
  generalize Real.exp (u - s) = v at hv hv1 ⊢
  generalize Channel.posteriorMean prior s z = M
  generalize Channel.posteriorMean prior u (Z z) = N
  generalize Channel.operatorTrace (Channel.posteriorCovariance prior s z) = ts
  generalize Channel.operatorTrace (Channel.posteriorCovariance prior u (Z z)) = tu
  generalize Channel.operatorTrace ((Channel.posteriorCovariance prior u (Z z)).comp
    (fderiv ℝ Z z)) = TT
  generalize Z z = X
  simp only [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
    RCLike.conj_to_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_self_eq_norm_sq, inv_pow]
  rw [real_inner_comm M N, real_inner_comm M z, real_inner_comm M X, real_inner_comm N z,
    real_inner_comm N X]
  field_simp
  ring

end SqrtDiffusion.Posterior
