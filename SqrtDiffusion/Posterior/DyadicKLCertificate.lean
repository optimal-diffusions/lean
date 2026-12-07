import SqrtDiffusion.Posterior.DyadicKLComparison
import SqrtDiffusion.Posterior.ForwardMoments

/-!
# `lem:dyadic-kl-certificate`: the dyadic certificate for forward KL

Deterministic statement on the actual Gaussian channel posteriors. Starting moment
`PosteriorExpMoment prior s z κ K₀'` (the starting moment bound), cache error
`‖m̂ - m_s(z)‖² ≤ d₁`, `1 ≤ v_+ ≤ 1 + min(κ/2, 1)` (that is `3h ≤ τ_*(κ)`; note `v_+ ≤ 2`).
With `c = forwardMomentsExp κ`, `C = forwardMomentsConst κ`, `B = C(K₀' + d₁)`,
`K_H = B/c + d₁/2` and `T₀ = 2K₀'/κ + 2d₁` (explicit constants of
`docs/implementation/T5-dyadic-kl.md`), for every `J ≥ 1`
`KL(ν_0‖ν_{J+1}) - K_H(v_+-1)²/2 ≤ S*_KL ≤ 2KL(ν_0‖ν_{J+1}) + (3/2)K_H(v_+-1)² +
  2^{-J}((v_+-1)K_H + (v_+²-1)T₀/2)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- A nonnegative statistic with an exponential moment has first moment at most `D/a`. -/
theorem integral_le_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Θ : Ω → ℝ} (hΘ0 : ∀ ω, 0 ≤ Θ ω) (hΘm : Measurable Θ)
    {a D : ℝ} (ha : 0 < a) (hI : Integrable (fun ω => Real.exp (a * Θ ω)) ν)
    (hB : ∫ ω, Real.exp (a * Θ ω) ∂ν ≤ Real.exp D) :
    Integrable Θ ν ∧ ∫ ω, Θ ω ∂ν ≤ D / a := by
  have hint : Integrable Θ ν := by
    refine (hI.const_mul (1 / a)).mono' hΘm.aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hΘ0 ω)]
    have h1 := Real.add_one_le_exp (a * Θ ω)
    have h2 : Θ ω ≤ 1 / a * Real.exp (a * Θ ω) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha]
      linarith
    exact h2
  refine ⟨hint, ?_⟩
  have hJ := exp_integral_le_integral_exp_real (μ := ν) (fun ω => a * Θ ω) (hint.const_mul a) hI
  rw [integral_const_mul] at hJ
  have := (Real.exp_le_exp.mp (hJ.trans hB))
  rw [le_div_iff₀ ha]
  linarith

section Moments

variable {prior}
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {vp : ℝ}

/-- The residual-fluctuation statistic is dominated by the exponential-moment statistic. -/
theorem abs_inner_residual_le (s : ℝ) (z mhat y : EuclideanSpace ℝ ι) :
    |⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫| ≤
      channelExpMomentStatistic prior s z y +
        ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 / 2 := by
  set U := Channel.posteriorFluctuation prior s z y with hU
  set δ := mhat - Channel.posteriorMean prior s z with hδ
  have hr : Tests.cachedResidual z mhat = (z - Channel.posteriorMean prior s z) - δ := by
    unfold Tests.cachedResidual; rw [hδ]; abel
  rw [hr, inner_sub_left]
  have h1 : |⟪δ, U⟫| ≤ ‖δ‖ * ‖U‖ := abs_real_inner_le_norm _ _
  have h2 : ‖δ‖ * ‖U‖ ≤ (‖δ‖ ^ 2 + ‖U‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖δ‖ - ‖U‖)]
  have h3 := abs_sub (⟪z - Channel.posteriorMean prior s z, U⟫) ⟪δ, U⟫
  unfold channelExpMomentStatistic eulerTiltStatistic
  nlinarith [abs_nonneg ⟪z - Channel.posteriorMean prior s z, U⟫, sq_nonneg ‖U‖]

/-- The exponent `cachedSignal = fluctuation + (m_s - m̂)`. -/
theorem cachedSignal_eq_fluctuation_sub (s : ℝ) (z mhat y : EuclideanSpace ℝ ι) :
    Tests.cachedSignal s mhat y =
      Channel.posteriorFluctuation prior s z y - (mhat - Channel.posteriorMean prior s z) := by
  unfold Tests.cachedSignal Channel.posteriorFluctuation
  abel

/-- `E_ν klH - E_{ν_0} klH = E_ν ⟪r̂, U⟫` where `U` is the fluctuation at the starting point. -/
theorem klK_eq_integral_inner (θ : ℝ) :
    klK prior s z mhat vp θ =
      ∫ y, ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫
        ∂klPosterior prior s z mhat vp θ := by
  have hkH (t : ℝ) (w : EuclideanSpace ℝ ι) :
      ∫ y, klH s z mhat y ∂Channel.posterior prior t w =
        ∫ y, ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫
          ∂Channel.posterior prior t w -
          ⟪Tests.cachedResidual z mhat, mhat - Channel.posteriorMean prior s z⟫ := by
    have hU : Integrable (Channel.posteriorFluctuation prior s z) (Channel.posterior prior t w) :=
      (((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp s)).sub
        (memLp_const _)).integrable (by norm_num)
    have heq : ∀ y, klH s z mhat y =
        ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫ -
          ⟪Tests.cachedResidual z mhat, mhat - Channel.posteriorMean prior s z⟫ := by
      intro y
      unfold klH
      rw [cachedSignal_eq_fluctuation_sub (prior := prior) s z mhat y, inner_sub_right]
    simp_rw [heq]
    rw [integral_sub (hU.const_inner _) (integrable_const _)]
    simp
  have h0 : ∫ y, ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫
      ∂Channel.posterior prior s z = 0 := by
    have hU : Integrable (Channel.posteriorFluctuation prior s z) (Channel.posterior prior s z) :=
      (((Channel.memLp_posterior_nat prior s z 2).const_smul (Real.exp s)).sub
        (memLp_const _)).integrable (by norm_num)
    rw [integral_inner hU, Channel.integral_posteriorFluctuation, inner_zero_right]
  unfold klK klPosterior
  rw [hkH, hkH, h0]
  ring

/-- **Moment input.** The uniform bound `|k_θ| ≤ B/c + d₁/2` on `[0,1]`. -/
theorem klK_abs_le {κ K0 d1 : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1)
    (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |klK prior s z mhat vp θ| ≤
      forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2 := by
  set v := klScale vp θ with hv
  have hv1 : 1 ≤ v := one_le_klScale hvp1 hθ0
  have hvle : v ≤ vp := klScale_le hvp1 hθ1
  have hvpos : 0 < v := by linarith
  have hv2 : v ≤ 2 := by
    have := min_le_right (κ / 2) 1
    linarith
  set τ := Real.log v with hτdef
  have hτ0 : 0 ≤ τ := Real.log_nonneg hv1
  have hτ : τ ≤ forwardMomentsTauStar κ := by
    unfold forwardMomentsTauStar
    exact Real.log_le_log hvpos (hvle.trans hvp2)
  set δ := mhat - Channel.posteriorMean prior s z with hδ
  set Δ : EuclideanSpace ℝ ι := (v - 1) • δ with hΔ
  have hpt : Tests.cachedEulerPoint z mhat v = channelEulerPoint prior s τ z Δ := by
    unfold Tests.cachedEulerPoint channelEulerPoint
    rw [hτdef, Real.exp_log hvpos, hΔ, hδ]
    module
  obtain ⟨-, -, hI, hB⟩ := forwardPosteriorMoments prior s τ z Δ hκ hK0 hm hτ0 hτ
  have hΔsq : ‖Δ‖ ^ 2 ≤ d1 := by
    rw [hΔ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : (v - 1) ^ 2 ≤ 1 := by nlinarith
    calc (v - 1) ^ 2 * ‖δ‖ ^ 2 ≤ 1 * ‖δ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ d1 := by rw [one_mul]; exact hcache
  have hC := (forwardMomentsConst_pos κ).le
  have hc := forwardMomentsExp_pos hκ
  have hν : klPosterior prior s z mhat vp θ =
      Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) := by
    unfold klPosterior
    rw [← hpt]
  have hD : forwardMomentsConst κ * (K0 + ‖Δ‖ ^ 2) ≤ forwardMomentsConst κ * (K0 + d1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have : IsProbabilityMeasure (klPosterior prior s z mhat vp θ) := isProbabilityMeasure_klPosterior prior θ
  rw [← hν] at hI hB
  obtain ⟨hΘint, hΘle⟩ := integral_le_of_exp_moment (ν := klPosterior prior s z mhat vp θ)
    (Θ := channelExpMomentStatistic prior s z)
    (fun y => channelExpMomentStatistic_nonneg s z y) (measurable_channelExpMomentStatistic s z)
    hc hI hB
  have hΘle' : ∫ y, channelExpMomentStatistic prior s z y ∂klPosterior prior s z mhat vp θ ≤
      forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ :=
    hΘle.trans (div_le_div_of_nonneg_right hD hc.le)
  rw [klK_eq_integral_inner]
  have hU : Integrable (Channel.posteriorFluctuation prior s z) (klPosterior prior s z mhat vp θ) := by
    unfold klPosterior
    exact (((Channel.memLp_posterior_nat prior _ _ 2).const_smul (Real.exp s)).sub
      (memLp_const _)).integrable (by norm_num)
  have hbound : ∫ y, |⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫|
      ∂klPosterior prior s z mhat vp θ ≤
      ∫ y, (channelExpMomentStatistic prior s z y + d1 / 2) ∂klPosterior prior s z mhat vp θ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => abs_nonneg _)
      (hΘint.add (integrable_const _))
    filter_upwards [] with y
    have := abs_inner_residual_le (prior := prior) s z mhat y
    rw [← hδ] at this
    simp only [Pi.add_apply]
    linarith
  calc |∫ y, ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫
        ∂klPosterior prior s z mhat vp θ|
      ≤ ∫ y, |⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫|
        ∂klPosterior prior s z mhat vp θ := by
        have := norm_integral_le_integral_norm (μ := klPosterior prior s z mhat vp θ)
          (fun y => ⟪Tests.cachedResidual z mhat, Channel.posteriorFluctuation prior s z y⟫)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∫ y, (channelExpMomentStatistic prior s z y + d1 / 2) ∂klPosterior prior s z mhat vp θ :=
        hbound
    _ ≤ _ := by
        rw [integral_add hΘint (integrable_const _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith

theorem klWsq_pointwise_le (s : ℝ) (z mhat y : EuclideanSpace ℝ ι) :
    ‖Tests.cachedSignal s mhat y‖ ^ 2 ≤
      2 * ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 +
        2 * ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 := by
  rw [cachedSignal_eq_fluctuation_sub (prior := prior) s z mhat y]
  generalize Channel.posteriorFluctuation prior s z y = a
  generalize mhat - Channel.posteriorMean prior s z = b
  have := norm_sub_le a b
  have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem fluctuation_sq_le_statistic (s : ℝ) (z y : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ≤ channelExpMomentStatistic prior s z y := by
  unfold channelExpMomentStatistic eulerTiltStatistic
  have := abs_nonneg ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫
  linarith

/-- `E_0|W|² ≤ 2K₀'/κ + 2d₁`. -/
theorem klWsq_start_le {κ K0 d1 : ℝ} (hκ : 0 < κ)
    (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) :
    ∫ y, ‖Tests.cachedSignal s mhat y‖ ^ 2 ∂Channel.posterior prior s z ≤ 2 * K0 / κ + 2 * d1 := by
  obtain ⟨hΘint, hΘle⟩ := integral_le_of_exp_moment (ν := Channel.posterior prior s z)
    (Θ := channelExpMomentStatistic prior s z)
    (fun y => channelExpMomentStatistic_nonneg s z y) (measurable_channelExpMomentStatistic s z)
    hκ hm.1 hm.2
  have hUsq : Integrable (fun y => ‖Channel.posteriorFluctuation prior s z y‖ ^ 2)
      (Channel.posterior prior s z) :=
    (((Channel.memLp_posterior_nat prior s z 2).const_smul (Real.exp s)).sub
      (memLp_const _)).integrable_norm_pow'
  have hUle : ∫ y, ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ∂Channel.posterior prior s z ≤
      K0 / κ :=
    (integral_mono hUsq hΘint (fun y => fluctuation_sq_le_statistic (prior := prior) s z y)).trans hΘle
  have hmono : ∫ y, ‖Tests.cachedSignal s mhat y‖ ^ 2 ∂Channel.posterior prior s z ≤
      ∫ y, (2 * ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 +
          2 * ‖mhat - Channel.posteriorMean prior s z‖ ^ 2) ∂Channel.posterior prior s z :=
    integral_mono (integrable_klWsq prior s z) ((hUsq.const_mul 2).add (integrable_const _))
      (fun y => klWsq_pointwise_le (prior := prior) s z mhat y)
  have heq : ∫ y, (2 * ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 +
          2 * ‖mhat - Channel.posteriorMean prior s z‖ ^ 2) ∂Channel.posterior prior s z =
      2 * ∫ y, ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ∂Channel.posterior prior s z +
          2 * ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 := by
    rw [integral_add (hUsq.const_mul 2) (integrable_const _), integral_const_mul]
    simp
  have h3 := mul_le_mul_of_nonneg_left hUle (by norm_num : (0 : ℝ) ≤ 2)
  rw [heq] at hmono
  rw [mul_div_assoc]
  linarith

/-- **`lem:dyadic-kl-certificate`.** -/
theorem dyadic_kl_certificate {κ K0 d1 : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1)
    (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1) (J : ℕ) (hJ : 1 ≤ J) :
    (klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log vp) (Tests.cachedEulerPoint z mhat vp))).toReal -
        (forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) * ((vp - 1) ^ 2 / 2) ≤
        klQuadratureSum prior s z mhat vp J ∧
      klQuadratureSum prior s z mhat vp J ≤
        2 * (klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (s + Real.log vp) (Tests.cachedEulerPoint z mhat vp))).toReal +
        3 / 2 * ((forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) * (vp - 1) ^ 2) +
        (1 / 2 : ℝ) ^ J * ((vp - 1) * (forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) +
          (vp ^ 2 - 1) / 2 * (2 * K0 / κ + 2 * d1)) := by
  set KH := forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2 with hKH
  have hK : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → |klK prior s z mhat vp θ| ≤ KH :=
    fun θ h0 h1 => klK_abs_le hκ hK0 hm hcache hvp1 hvp2 h0 h1
  obtain ⟨h1, h2⟩ := dyadicKL_comparison prior (s := s) (z := z) (mhat := mhat) hvp1 J hJ hK
  have hφ1 : klPhiEntropy prior s z mhat vp 1 = (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log vp) (Tests.cachedEulerPoint z mhat vp))).toReal := by
    unfold klPhiEntropy
    rw [klPosterior_one prior hvp1]
  have hG := klG_one_le prior hvp1 (hK 1 zero_le_one le_rfl)
  have hT0 := klWsq_start_le (prior := prior) (mhat := mhat) hκ hm hcache
  have hvv : 0 ≤ (vp ^ 2 - 1) / 2 := by nlinarith
  have hGle : klG prior s z mhat vp 1 ≤ (vp - 1) * KH + (vp ^ 2 - 1) / 2 * (2 * K0 / κ + 2 * d1) :=
    hG.trans (by nlinarith [mul_le_mul_of_nonneg_left hT0 hvv])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  rw [hφ1] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hGle hpow]

/-- The scalar `g_θ` is the manuscript's `g_j` of `eq:kl-quadrature-scalars`, expressed through
`ζ_j = v_j^{-1}m_{u_j}(z_j) - m̂` and `tr A_j = tr Σ_j + |ζ_j|²`. -/
theorem klG_eq_formula (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) :
    klG prior s z mhat vp θ =
      (vp - 1) * ⟪Tests.cachedResidual z mhat,
          Tests.mixedTimeMeanOffset prior s z mhat (klScale vp θ) -
            Tests.mixedTimeMeanOffset prior s z mhat 1⟫ -
        (vp ^ 2 - 1) / 2 *
          (Matrix.trace (Tests.mixedTimeCovarianceMatrix prior s z mhat (klScale vp θ)) -
            Matrix.trace (Tests.mixedTimeCovarianceMatrix prior s z mhat 1) +
            ‖Tests.mixedTimeMeanOffset prior s z mhat (klScale vp θ)‖ ^ 2 -
            ‖Tests.mixedTimeMeanOffset prior s z mhat 1‖ ^ 2) := by
  have hw : 0 < klScale vp θ := by linarith [one_le_klScale hvp hθ]
  have h1 := Tests.integral_cachedMixedTimeExponent_at_scale prior s vp z mhat hw
  have h0 := Tests.integral_cachedMixedTimeExponent_at_scale prior s vp z mhat (w := 1) (by norm_num)
  simp only [Real.log_one, add_zero, Tests.cachedEulerPoint, sub_self, zero_smul] at h0
  unfold klG klPosterior klPhi
  rw [h1, h0]
  rw [inner_sub_right]
  ring

end Moments

/-- `e^{3h} - 1 ≤ 6h` for `0 ≤ h` with `e^{3h} ≤ 2`. -/
theorem exp_three_mul_sub_one_le {h : ℝ} (hh : 0 ≤ h) (h2 : Real.exp (3 * h) ≤ 2) :
    Real.exp (3 * h) - 1 ≤ 6 * h := by
  have h1 : Real.exp (3 * h) - 1 ≤ 3 * h * Real.exp (3 * h) := by
    have := Real.add_one_le_exp (-(3 * h))
    have hx : Real.exp (-(3 * h)) * Real.exp (3 * h) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (3 * h)]
  nlinarith

/-- **`lem:dyadic-kl-certificate`, with `v_+ = e^{3h}`.** Writing `K_H = C(K₀'+d₁)/c + d₁/2` and
`T₀ = 2K₀'/κ + 2d₁`, both sides of `eq:dyadic-kl-comparison` hold with the additive terms
`18h²K_H` (lower), `54h²K_H + 2^{-J}h(6K_H + 9T₀)` (upper), where `3h ≤ τ_*(κ)`. -/
theorem dyadic_kl_certificate_exp {ι : Type*} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {κ K0 d1 h : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1)
    (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar κ) (J : ℕ) (hJ : 1 ≤ J) :
    (klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal -
        18 * h ^ 2 * (forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) ≤
        klQuadratureSum prior s z mhat (Real.exp (3 * h)) J ∧
      klQuadratureSum prior s z mhat (Real.exp (3 * h)) J ≤
        2 * (klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal +
        54 * h ^ 2 * (forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) +
        (1 / 2 : ℝ) ^ J * h * (6 * (forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2) +
          9 * (2 * K0 / κ + 2 * d1)) := by
  have hvp1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 1 + min (κ / 2) 1 := exp_le_of_le_forwardMomentsTauStar hκ h3
  have hv2 : Real.exp (3 * h) ≤ 2 := by
    have := min_le_right (κ / 2) 1
    linarith
  have hsub := exp_three_mul_sub_one_le hh0 hv2
  have hsub0 : 0 ≤ Real.exp (3 * h) - 1 := by linarith
  obtain ⟨hlo, hup⟩ := dyadic_kl_certificate (prior := prior) hκ hK0 hm hcache hvp1 hvp2 J hJ
  rw [Real.log_exp] at hlo hup
  have hKH : 0 ≤ forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2 := by
    have := forwardMomentsExp_pos hκ
    have := (forwardMomentsConst_pos κ).le
    have hd1 : 0 ≤ d1 := (sq_nonneg _).trans hcache
    positivity
  have hT0 : 0 ≤ 2 * K0 / κ + 2 * d1 := by
    have hd1 : 0 ≤ d1 := (sq_nonneg _).trans hcache
    positivity
  set KH := forwardMomentsConst κ * (K0 + d1) / forwardMomentsExp κ + d1 / 2
  set T0 := 2 * K0 / κ + 2 * d1
  have hsq : (Real.exp (3 * h) - 1) ^ 2 ≤ 36 * h ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hsq hKH
    linarith
  · refine hup.trans ?_
    have h1 : 3 / 2 * (KH * (Real.exp (3 * h) - 1) ^ 2) ≤ 54 * h ^ 2 * KH := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hKH]
    have h2 : (Real.exp (3 * h) - 1) * KH + (Real.exp (3 * h) ^ 2 - 1) / 2 * T0 ≤
        h * (6 * KH + 9 * T0) := by
      have hp : (Real.exp (3 * h) ^ 2 - 1) / 2 ≤ 9 * h := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsub hKH, mul_le_mul_of_nonneg_right hp hT0]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hpow]

end SqrtDiffusion.Posterior
