import SqrtDiffusion.Algorithm.Execution.FineTrajectoryReal
import SqrtDiffusion.Posterior.RealTiltedInterpolationJeffreys
import SqrtDiffusion.Posterior.ExponentialMomentMean
import SqrtDiffusion.Posterior.ChannelCovarianceTraceMoment

/-! # Jeffreys divergence along the Euler tilt, from the exponential moment bound (T4 / F3)

Source: `lem:single-panel-fine`, the density paragraph: with `Φ` the tilt exponent `eq:euler-tilt`
and `H = e^Φ / E_s e^Φ`, `Jt(ν_{s,z}, ν_{u, Z^E(u)+Δ}) ≲ τ² d₁²` when `|Δ|` is within the displacement
bound.  The proof here applies the library theorem `jeffreysDiv_real_tilted_interpolation_le`
(real centered tilt, no interpolation family) to `A = (Φ - E_sΦ)/ε`, `ε = e^{2τ} - 1`, dominated by
`Θ = ½|r·U| + κ|U| + ½|U|² + ½ tr C_s`, `κ = e^τ|Δ|/ε`, with exponent `θ = c`.  All constants are
explicit; nothing is assumed beyond `PosteriorExpMoment` (`eq:exp-moment`) at `(s, z)`. -/
noncomputable section
namespace SqrtDiffusion.Posterior
open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Adding a real constant to an integrable exponent does not change the tilted law. -/
theorem fine_real_tilt_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (he : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  let := isProbabilityMeasure_tilted he
  have h := tilted_tilted he (fun _ => c)
  rw [tilted_const] at h
  exact h.symm

/-- The covariance trace is controlled by the exponential moment bound:
`0 ≤ tr C_u(x) ≤ D/θ` when `E exp{θ(|U|² + |r·U|)} ≤ e^D` under `ν_{u,x}`. -/
theorem posteriorTrace_le_of_expMoment {u : ℝ} {x : EuclideanSpace ℝ ι} {θ D : ℝ} (hθ : 0 < θ)
    (hm : PosteriorExpMoment prior u x θ D) :
    0 ≤ Channel.operatorTrace (Channel.posteriorCovariance prior u x) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior u x) ≤ D / θ := by
  obtain ⟨h0, h1⟩ := posteriorCovariance_trace_nonneg_le_statistic prior u u x x
  refine ⟨h0, h1.trans ?_⟩
  have := (integrable_and_integral_le_of_exp_bound (measurable_channelExpMomentStatistic u x)
    (channelExpMomentStatistic_nonneg u x) hθ hm.1 hm.2).2
  simpa using this

/-- **Jeffreys divergence of an Euler-tilted posterior, quadratic in the tilt size.**
With `v = e^τ`, `ε = v² - 1 > 0` and `PosteriorExpMoment prior s z c (C d₁)`, `C, d₁ ≥ 1`,
the hypotheses `c (v|Δ|)² ≤ 2 C d₁ ε²` (displacement small against the tilt) and
`160 ε C d₁ ≤ c` give finiteness and
`Jt(ν_{s,z}, ν_{s+τ, z + (v-1) m_s + Δ}) ≤ 1792 (ε (5/2) C d₁ / c)²`. -/
theorem fineEuler_jeffreys_le (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d1 : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hd1 : 1 ≤ d1)
    (hm : PosteriorExpMoment prior s z c (C * d1)) (hτ : 0 < τ)
    (hκ : c * (Real.exp τ * ‖Δ‖) ^ 2 ≤ 2 * C * d1 * (Real.exp τ ^ 2 - 1) ^ 2)
    (hε : 160 * (Real.exp τ ^ 2 - 1) * C * d1 ≤ c) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≠ ∞ ∧
    (jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ))).toReal ≤
      1792 * ((Real.exp τ ^ 2 - 1) * ((5 / 2) * C * d1) / c) ^ 2 := by
  have hv1 : 1 < Real.exp τ := by linarith [Real.add_one_lt_exp hτ.ne']
  set v := Real.exp τ with hv
  set ε := v ^ 2 - 1 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; nlinarith
  set μ := Channel.posterior prior s z with hμ
  have hUm := measurable_posteriorFluctuation (prior := prior) s z
  have hU2 : MemLp (Channel.posteriorFluctuation prior s z) 2 μ :=
    Channel.memLp_posteriorFluctuation prior s z 2
  have hUi : Integrable (Channel.posteriorFluctuation prior s z) μ :=
    hU2.integrable (by norm_num)
  set r := z - Channel.posteriorMean prior s z with hr
  set T := Channel.operatorTrace (Channel.posteriorCovariance prior s z) with hT
  obtain ⟨hT0, hT1⟩ := posteriorTrace_le_of_expMoment prior hc hm
  set Φ := channelEulerTiltExponent prior s τ z Δ with hΦ
  have hΦi : Integrable Φ μ := integrable_channelEulerTiltExponent_posterior prior s τ s z Δ z
  have hΦm : Measurable Φ := by
    show Measurable (fun y => ⟪(Real.exp τ - 1) • r + Real.exp τ • Δ,
      Channel.posteriorFluctuation prior s z y⟫ - (Real.exp τ ^ 2 - 1) *
        ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 / 2)
    exact (measurable_const.inner hUm).sub (((hUm.norm.pow_const 2).const_mul _).div_const 2)
  set I := ∫ y, Φ y ∂μ with hIdef
  have hI : I = -(ε / 2) * T := by
    have h := integral_channelEulerTiltExponent_posterior prior s τ z Δ s z
    rw [hIdef]
    change (∫ y, channelEulerTiltExponent prior s τ z Δ y ∂Channel.posterior prior s z) = _
    rw [h]
    simp [hεdef, hT, ← hv]
  -- the centered normalized exponent
  set A : EuclideanSpace ℝ ι → ℝ := fun y => (Φ y - I) / ε with hA
  have hAm : Measurable A := (hΦm.sub_const I).div_const ε
  have hAi : Integrable A μ := (hΦi.sub (integrable_const I)).div_const ε
  have hA0 : (∫ y, A y ∂μ) = 0 := by
    simp only [hA]
    rw [integral_div, integral_sub hΦi (integrable_const I)]
    simp [hIdef]
  have hAexp : ∀ y, A y = (v - 1) / ε * ⟪r, Channel.posteriorFluctuation prior s z y⟫ +
      v / ε * ⟪Δ, Channel.posteriorFluctuation prior s z y⟫ -
        ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 / 2 + T / 2 := by
    intro y
    simp only [hA, hΦ, channelEulerTiltExponent, channelEulerExponent, hI, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    field_simp
    ring
  -- domination
  set κ' := v * ‖Δ‖ / ε with hκ'
  set Θ : EuclideanSpace ℝ ι → ℝ := fun y =>
    (1 / 2) * |⟪r, Channel.posteriorFluctuation prior s z y⟫| +
      κ' * ‖Channel.posteriorFluctuation prior s z y‖ +
      (1 / 2) * ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 + T / 2 with hΘ
  have hΘm : Measurable Θ := by
    have h1 : Measurable (fun y => ⟪r, Channel.posteriorFluctuation prior s z y⟫) :=
      measurable_const.inner hUm
    exact ((((continuous_abs.measurable.comp h1).const_mul _).add (hUm.norm.const_mul _)).add
      ((hUm.norm.pow_const 2).const_mul _)).add_const _
  have hΘ0 : ∀ y, 0 ≤ Θ y := by
    intro y
    have : 0 ≤ κ' := by rw [hκ']; positivity
    simp only [hΘ]
    positivity
  have hp0 : 0 ≤ (v - 1) / ε := by positivity
  have hp1 : (v - 1) / ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hεpos, hεdef]
    nlinarith
  have hdom : ∀ y, |A y| ≤ Θ y := by
    intro y
    rw [hAexp y]
    set a := ⟪r, Channel.posteriorFluctuation prior s z y⟫ with ha
    set b := ⟪Δ, Channel.posteriorFluctuation prior s z y⟫ with hb
    set n := ‖Channel.posteriorFluctuation prior s z y‖ with hn
    have hb' : |b| ≤ ‖Δ‖ * n := abs_real_inner_le_norm _ _
    have hq0 : 0 ≤ v / ε := by positivity
    have h1 : |(v - 1) / ε * a| ≤ (1 / 2) * |a| := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    have h2 : |v / ε * b| ≤ κ' * n := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc v / ε * |b| ≤ v / ε * (‖Δ‖ * n) := mul_le_mul_of_nonneg_left hb' hq0
        _ = κ' * n := by rw [hκ']; ring
    have h3 : |-(n ^ 2 / 2)| = (1 / 2) * n ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; ring
    have h4 : |T / 2| = T / 2 := abs_of_nonneg (by linarith)
    calc |(v - 1) / ε * a + v / ε * b - n ^ 2 / 2 + T / 2|
        = |((v - 1) / ε * a + v / ε * b + (-(n ^ 2 / 2))) + T / 2| := by ring_nf
      _ ≤ |(v - 1) / ε * a + v / ε * b + (-(n ^ 2 / 2))| + |T / 2| := abs_add_le _ _
      _ ≤ (|(v - 1) / ε * a + v / ε * b| + |-(n ^ 2 / 2)|) + |T / 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((|(v - 1) / ε * a| + |v / ε * b|) + |-(n ^ 2 / 2)|) + |T / 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [h3, h4]; simp only [hΘ]; linarith
  -- exponential moment of cΘ
  have hκsq : c * κ' ^ 2 ≤ 2 * C * d1 := by
    have : c * κ' ^ 2 = c * (v * ‖Δ‖) ^ 2 / ε ^ 2 := by rw [hκ']; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    exact hκ
  have hpoint : ∀ y, Real.exp (c * Θ y) ≤
      Real.exp (c * κ' ^ 2 / 2 + c * T / 2) * Real.exp (c * channelExpMomentStatistic prior s z y) := by
    intro y
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hn : κ' * ‖Channel.posteriorFluctuation prior s z y‖ ≤
        (κ' ^ 2 + ‖Channel.posteriorFluctuation prior s z y‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (κ' - ‖Channel.posteriorFluctuation prior s z y‖)]
    have hs : channelExpMomentStatistic prior s z y =
        ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 +
          |⟪r, Channel.posteriorFluctuation prior s z y⟫| := rfl
    have ha := abs_nonneg ⟪r, Channel.posteriorFluctuation prior s z y⟫
    simp only [hΘ, hs]
    nlinarith [mul_le_mul_of_nonneg_left hn hc.le]
  have hexpi : Integrable (fun y => Real.exp (c * Θ y)) μ := by
    have h1 : Integrable (fun y => Real.exp (c * κ' ^ 2 / 2 + c * T / 2) *
        Real.exp (c * channelExpMomentStatistic prior s z y)) μ := hm.1.const_mul _
    refine h1.mono' ((hΘm.const_mul c).exp).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint y
  have hK : Real.exp (c * κ' ^ 2 / 2 + c * T / 2) ≤ Real.exp ((3 / 2) * C * d1) := by
    apply Real.exp_le_exp.2
    have hcT : c * T ≤ C * d1 := by
      have := mul_le_mul_of_nonneg_left hT1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    nlinarith
  have hexpb : (∫ y, Real.exp (c * Θ y) ∂μ) ≤ Real.exp ((5 / 2) * C * d1) := by
    calc (∫ y, Real.exp (c * Θ y) ∂μ)
        ≤ ∫ y, Real.exp (c * κ' ^ 2 / 2 + c * T / 2) *
            Real.exp (c * channelExpMomentStatistic prior s z y) ∂μ :=
          integral_mono hexpi (hm.1.const_mul _) hpoint
      _ = Real.exp (c * κ' ^ 2 / 2 + c * T / 2) *
            ∫ y, Real.exp (c * channelExpMomentStatistic prior s z y) ∂μ := integral_const_mul _ _
      _ ≤ Real.exp ((3 / 2) * C * d1) * Real.exp (C * d1) :=
          mul_le_mul hK hm.2 (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((5 / 2) * C * d1) := by rw [← Real.exp_add]; ring_nf
  have hD1 : (1 : ℝ) ≤ (5 / 2) * C * d1 := by nlinarith
  have hc64 : 64 * |ε| * ((5 / 2) * C * d1) ≤ c := by
    rw [abs_of_pos hεpos]; nlinarith
  have : ∀ i : Empty, IsProbabilityMeasure ((fun e : Empty => (e.elim : Measure (EuclideanSpace ℝ ι))) i) :=
    fun i => i.elim
  obtain ⟨he, hJ, hB⟩ := jeffreysDiv_real_tilted_interpolation_le (μ := μ)
    (fun e : Empty => (e.elim : Measure (EuclideanSpace ℝ ι)))
    (fun i => i.elim) (fun i => i.elim) (fun _ => (0 : ℝ)) (fun i => i.elim)
    (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; norm_num)
    A Θ hAm hAi hA0 hΘm hΘ0 hdom c ((5 / 2) * C * d1) ε hc hD1 hc64 hexpi hexpb
  have hf : (fun x => (∑ i : Empty, (fun _ : Empty => (0 : ℝ)) i *
      llr ((fun e : Empty => (e.elim : Measure (EuclideanSpace ℝ ι))) i) μ x) + ε * A x) =
      fun x => Φ x - I := by
    funext x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hA]
    field_simp
  rw [hf] at he hJ hB
  have hlaw : Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ) =
      μ.tilted (fun x => Φ x - I) := by
    have h1 := posterior_channelEuler_eq_tilted prior s τ z Δ
    rw [h1]
    have h2 := fine_real_tilt_add_const he I
    simp only [sub_add_cancel] at h2
    exact h2
  rw [hlaw]
  refine ⟨hJ, ?_⟩
  have hnn : 0 ≤ 1792 * (|ε| * ((5 / 2) * C * d1) / c) ^ 2 := by positivity
  have := ENNReal.toReal_le_of_le_ofReal hnn (by simpa using hB)
  rwa [abs_of_pos hεpos] at this

end SqrtDiffusion.Posterior
