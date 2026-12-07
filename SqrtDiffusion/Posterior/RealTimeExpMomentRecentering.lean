import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseRealMoment
import SqrtDiffusion.Posterior.EulerTiltRecentering
import SqrtDiffusion.Posterior.ExponentialMomentMean

/-! # Real-time recentering of the exponential moment bound

The exponential moment bound `eq:exp-moment` at a point `(t,x)` follows from an exponential moment of
the statistic centred at the starting point `(s,z)` under the posterior `nu_{t,x}`, together with a bound
on the displacement `x - z - (e^{t-s} - 1) m_s(z)`.  The identities used are the manuscript's
`Y_t - m_t = v U - zeta` and `r_t = r_s + Delta - zeta` with `v = e^{t-s}`.
The mean offset `zeta` is controlled by Jensen's inequality under `nu_{t,x}` itself, so no covariance,
residual-norm or `L^2`-weight hypothesis is needed.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Jensen for vector means: `‖∫ U‖² ≤ ∫ ‖U‖²`. -/
theorem norm_sq_integral_le_integral_norm_sq_vec {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {U : Ω → EuclideanSpace ℝ ι} (hU : Integrable U ν)
    (hU2 : Integrable (fun y => ‖U y‖ ^ 2) ν) :
    ‖∫ y, U y ∂ν‖ ^ 2 ≤ ∫ y, ‖U y‖ ^ 2 ∂ν := by
  set m := ∫ y, U y ∂ν with hm
  have h1 : ‖m‖ ^ 2 = ∫ y, ⟪m, U y⟫ ∂ν := by
    rw [integral_inner hU, ← hm, real_inner_self_eq_norm_sq]
  have hi : Integrable (fun y => ⟪m, U y⟫) ν := hU.const_inner m
  have hle : (∫ y, ⟪m, U y⟫ ∂ν) ≤ ∫ y, (‖m‖ ^ 2 / 2 + ‖U y‖ ^ 2 / 2) ∂ν := by
    apply integral_mono hi ((integrable_const _).add (hU2.div_const 2))
    intro y
    have := real_inner_le_norm m (U y)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖m‖ - ‖U y‖), norm_nonneg m, norm_nonneg (U y)]
  rw [integral_add (integrable_const _) (hU2.div_const 2)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div] at hle
  linarith


/-- Real-time recentering identities for the exponential moment statistic:
`Y_t - m_t(x) = v U - ζ` and `r_t = r_s + Δ - ζ` with `v = e^{t-s}`. -/
theorem channelExpMomentStatistic_recentered (s t : ℝ) (z x y : EuclideanSpace ℝ ι) :
    channelExpMomentStatistic prior t x y =
      eulerTiltStatistic ((z - Channel.posteriorMean prior s z) +
          channelPosteriorPairDisplacement prior s t z x -
          (Channel.posteriorMean prior t x - Real.exp (t - s) • Channel.posteriorMean prior s z))
        (Real.exp (t - s) • Channel.posteriorFluctuation prior s z y -
          (Channel.posteriorMean prior t x - Real.exp (t - s) • Channel.posteriorMean prior s z)) := by
  unfold channelExpMomentStatistic
  congr 1
  · unfold channelPosteriorPairDisplacement
    module
  · unfold Channel.posteriorFluctuation
    rw [smul_sub, smul_smul, ← Real.exp_add]
    have : t - s + s = t := by ring
    rw [this]
    module

/-- **Real-time recentering of the exponential moment.** An exponential moment of the starting-point
centred statistic `|U|² + |r_s·U|` under `ν_{t,x}`, together with a bound on the displacement
`Δ = x - z - (e^{t-s}-1) m_s(z)`, gives the exponential moment `eq:exp-moment` at `(t,x)`
(constant `c₀/12`, budget `3K+δ²`).  The mean offset terms are controlled by Jensen under `ν_{t,x}`;
no residual-norm or covariance hypothesis enters. -/
theorem posteriorExpMoment_of_common_centre (s t : ℝ) (z x : EuclideanSpace ℝ ι)
    {c₀ K δ : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hK : 0 ≤ K)
    (hst : s ≤ t) (hv : Real.exp (t - s) ≤ 2)
    (hδ : ‖channelPosteriorPairDisplacement prior s t z x‖ ≤ δ)
    (hexp : Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior t x))
    (hmom : (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t x) ≤ Real.exp K) :
    PosteriorExpMoment prior t x (c₀ / 12) (3 * K + δ ^ 2) := by
  set ν := Channel.posterior prior t x with hν
  set Θs := channelExpMomentStatistic prior s z with hΘs
  set v := Real.exp (t - s) with hvdef
  set U := Channel.posteriorFluctuation prior s z with hU
  set r := z - Channel.posteriorMean prior s z with hr
  set Δ := channelPosteriorPairDisplacement prior s t z x with hΔ
  set ζ := Channel.posteriorMean prior t x - v • Channel.posteriorMean prior s z with hζ
  have hv1 : 1 ≤ v := Real.one_le_exp (by linarith)
  have hv0 : 0 < v := by linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hv4 : v ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ hv0.le hv 2
    linarith
  -- the starting-point statistic is integrable with a linear mean bound
  have hmeas : Measurable Θs := measurable_channelExpMomentStatistic s z
  have hnn : ∀ y, 0 ≤ Θs y := channelExpMomentStatistic_nonneg s z
  obtain ⟨hΘi, hΘm⟩ := integrable_and_integral_le_of_exp_bound hmeas hnn hc₀ hexp hmom
  have hUm : Measurable U := measurable_posteriorFluctuation s z
  have hUL2 : MemLp U 2 ν := memLp_posteriorFluctuation_posterior s z t x
  have hUi : Integrable U ν := hUL2.integrable (by norm_num)
  have hnormsq : ∀ y, ‖U y‖ ^ 2 ≤ Θs y := fun y => by
    simp only [hΘs, channelExpMomentStatistic, eulerTiltStatistic, hU]
    linarith [abs_nonneg ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫]
  have hinner : ∀ y, |⟪r, U y⟫| ≤ Θs y := fun y => by
    simp only [hΘs, channelExpMomentStatistic, eulerTiltStatistic, hU]
    linarith [sq_nonneg ‖Channel.posteriorFluctuation prior s z y‖]
  have hU2i : Integrable (fun y => ‖U y‖ ^ 2) ν :=
    hΘi.mono' (hUm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnormsq y)
  have hinnerm : Measurable (fun y => ⟪r, U y⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hUm
  have hIi : Integrable (fun y => |⟪r, U y⟫|) ν :=
    hΘi.mono' (continuous_abs.measurable.comp hinnerm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs]; exact hinner y)
  -- the mean of `U` under `ν_{t,x}` is the tested mean offset
  have hmean : (∫ y, U y ∂ν) = testedMeanOffset prior s z t x := by
    have hsi : Integrable (fun y : EuclideanSpace ℝ ι => Real.exp s • y) ν :=
      (memLp_signal_posterior prior s t x).integrable (by norm_num)
    have h1 : (∫ y, U y ∂ν) = (∫ y, Real.exp s • y ∂ν) - Channel.posteriorMean prior s z := by
      simp only [hU, Channel.posteriorFluctuation]
      rw [integral_sub hsi (integrable_const _)]
      simp
    rw [h1, hν, integral_signal_posterior]
    rfl
  set ζt := testedMeanOffset prior s z t x with hζt
  have hζv : ζ = v • ζt := by
    simp only [hζ, hζt, testedMeanOffset, hvdef]
    rw [smul_sub, smul_smul, ← Real.exp_add]
    have : t - s + (s - t) = 0 := by ring
    rw [this]
    simp
  have hζt2 : ‖ζt‖ ^ 2 ≤ K / c₀ := by
    rw [← hmean]
    exact (norm_sq_integral_le_integral_norm_sq_vec hUi hU2i).trans
      ((integral_mono hU2i hΘi hnormsq).trans hΘm)
  have hζtr : |⟪r, ζt⟫| ≤ K / c₀ := by
    rw [← hmean, ← integral_inner hUi]
    exact (abs_integral_le_integral_abs).trans ((integral_mono hIi hΘi hinner).trans hΘm)
  have hζn : ‖ζ‖ ^ 2 ≤ 4 * (K / c₀) := by
    rw [hζv, norm_smul, mul_pow, Real.norm_of_nonneg hv0.le]
    exact (mul_le_mul hv4 hζt2 (sq_nonneg _) (by norm_num))
  have hζr : |⟪r, ζ⟫| ≤ 2 * (K / c₀) := by
    rw [hζv, inner_smul_right, abs_mul, abs_of_pos hv0]
    have h2 : v ≤ 2 := hv
    calc v * |⟪r, ζt⟫| ≤ 2 * |⟪r, ζt⟫| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ 2 * (K / c₀) := mul_le_mul_of_nonneg_left hζtr (by norm_num)
  have hΔn : ‖Δ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hB : 4 * ‖ζ‖ ^ 2 + ‖Δ‖ ^ 2 + |⟪r, ζ⟫| ≤ 18 * (K / c₀) + δ ^ 2 := by linarith
  have hpt : ∀ y, channelExpMomentStatistic prior t x y ≤
      12 * Θs y + (18 * (K / c₀) + δ ^ 2) := by
    intro y
    rw [channelExpMomentStatistic_recentered prior s t z x y]
    have h := eulerTiltStatistic_recenter_le r Δ ζ (v • U y)
    have hs : eulerTiltStatistic r (v • U y) ≤ 4 * Θs y := by
      have hv2 : v ≤ 2 := hv
      have hΘ : Θs y = ‖U y‖ ^ 2 + |⟪r, U y⟫| := rfl
      rw [hΘ]
      simp only [eulerTiltStatistic, norm_smul, inner_smul_right, abs_mul, Real.norm_of_nonneg hv0.le,
        abs_of_pos hv0]
      have h1 := sq_nonneg ‖U y‖
      have h2 := abs_nonneg ⟪r, U y⟫
      have h4 : (v * ‖U y‖) ^ 2 ≤ 4 * ‖U y‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hv4 h1
      have h5 : v * |⟪r, U y⟫| ≤ 2 * |⟪r, U y⟫| := mul_le_mul_of_nonneg_right hv2 h2
      linarith
    linarith
  -- assemble
  set θ' := c₀ / 12 with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hdom : ∀ y, Real.exp (θ' * channelExpMomentStatistic prior t x y) ≤
      Real.exp (θ' * (18 * (K / c₀) + δ ^ 2)) * Real.exp (c₀ * Θs y) := by
    intro y
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hpt y) hθ'0.le
    rw [mul_add] at h1
    have e : θ' * (12 * Θs y) = c₀ * Θs y := by rw [hθ']; ring
    linarith
  have hmeasT : Measurable (fun y => Real.exp (θ' * channelExpMomentStatistic prior t x y)) :=
    ((measurable_channelExpMomentStatistic t x).const_mul θ').exp
  have hint : Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior t x y)) ν :=
    (hexp.const_mul (Real.exp (θ' * (18 * (K / c₀) + δ ^ 2)))).mono' hmeasT.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hdom y)
  refine ⟨hint, ?_⟩
  have hbound : (∫ y, Real.exp (θ' * channelExpMomentStatistic prior t x y) ∂ν) ≤
      Real.exp (θ' * (18 * (K / c₀) + δ ^ 2)) * Real.exp K := by
    calc _ ≤ ∫ y, Real.exp (θ' * (18 * (K / c₀) + δ ^ 2)) * Real.exp (c₀ * Θs y) ∂ν :=
          integral_mono hint (hexp.const_mul _) hdom
      _ = Real.exp (θ' * (18 * (K / c₀) + δ ^ 2)) * ∫ y, Real.exp (c₀ * Θs y) ∂ν :=
          integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)
  refine hbound.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : θ' * (18 * (K / c₀)) = 3 / 2 * K := by rw [hθ']; field_simp; ring
  have e2 : θ' * δ ^ 2 ≤ δ ^ 2 := by
    have : θ' ≤ 1 := by rw [hθ']; linarith
    exact mul_le_of_le_one_left (sq_nonneg δ) this
  rw [mul_add]
  linarith

section Budget
variable {prior}

/-- The budget of the exponential moment bound `eq:exp-moment` may be enlarged. -/
theorem PosteriorExpMoment.mono_budget {u : ℝ} {x : EuclideanSpace ℝ ι} {θ D D' : ℝ}
    (h : PosteriorExpMoment prior u x θ D) (hD : D ≤ D') : PosteriorExpMoment prior u x θ D' :=
  ⟨h.1, h.2.trans (Real.exp_le_exp.mpr hD)⟩

end Budget

end SqrtDiffusion.Posterior
