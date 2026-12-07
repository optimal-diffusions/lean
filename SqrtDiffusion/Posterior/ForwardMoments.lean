import SqrtDiffusion.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.Posterior.FineLocalNeighborhood

/-!
# Forward posterior moments (manuscript v3 `lem:forward-posterior-moments`)

Deterministic statement for the actual Gaussian channel posterior `ν_{s,z} = Channel.posterior prior s z`.
Write `U = e^s X₀ - m_s(z)`, `r = r_s(z)`, `Θ = |U|² + |r·U|` (the statistic of
`channelExpMomentStatistic prior s z`).  Assume the starting-point exponential moment
`PosteriorExpMoment prior s z κ K₀`.  For `0 ≤ τ ≤ τ_*(κ)` and every real `Δ`, at
`x = z + (e^τ - 1) m_s(z) + Δ` (`channelEulerPoint`):

* `|m_{s+τ}(x) - e^τ m_s(z)| ≤ C √(K₀ + |Δ|²)`;
* `E_{ν_{s+τ,x}} exp{c Θ_x} ≤ exp{C (K₀ + |Δ|²)}` (own-centred exponential moment `eq:exp-moment`);
* `E_{ν_{s+τ,x}} exp{c Θ} ≤ exp{C (K₀ + |Δ|²)}` (the starting-point statistic).

All constants are explicit functions of `κ` alone (`forwardMomentsTauStar`, `forwardMomentsExp`,
`forwardMomentsConst`); there is no smallness of `τ K₀` or of `Δ`.

Proof (manuscript, `app:local-posterior`): the likelihood identity `dν_{u,x}/dν_{s,z} = e^Φ/𝒵`
(`channelComplexTiltDensity_real`), Jensen's inequality for `𝒵 ≥ exp(-3K₀/4)`
(`forwardPartition_ge`), the sign of the quadratic term and Young's inequality for the weighted exponential
moment (`forwardTilt_pointwise`), transport to `ν_{u,x}` (`real_tilt_exp_moment_of_weighted`), the recentering
`posteriorExpMoment_of_common_centre`, and Jensen for the mean (`forward_meanOffset_sq_le`).
-/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Explicit constants -/

/-- The time threshold `τ_*(κ)`: `e^{τ_*} = 1 + min(κ/2, 1)`. -/
def forwardMomentsTauStar (κ : ℝ) : ℝ := Real.log (1 + min (κ / 2) 1)

/-- The exponent `c₀ = min(κ/4, 1)` of the starting-point statistic under the later posterior. -/
def forwardMomentsStartExp (κ : ℝ) : ℝ := min (κ / 4) 1

/-- The constant `C₁ = max(2, 4/κ)` of the starting-point statistic bound. -/
def forwardMomentsStartConst (κ : ℝ) : ℝ := max 2 (4 / κ)

/-- The exponent `c = c₀ / 12` of the lemma. -/
def forwardMomentsExp (κ : ℝ) : ℝ := forwardMomentsStartExp κ / 12

/-- The constant `C` of the lemma. -/
def forwardMomentsConst (κ : ℝ) : ℝ :=
  max (3 * forwardMomentsStartConst κ + 1)
    (2 * Real.sqrt (forwardMomentsStartConst κ / forwardMomentsStartExp κ))

theorem forwardMomentsStartExp_pos {κ : ℝ} (hκ : 0 < κ) : 0 < forwardMomentsStartExp κ :=
  lt_min (by linarith) one_pos

theorem forwardMomentsStartExp_le_one (κ : ℝ) : forwardMomentsStartExp κ ≤ 1 := min_le_right _ _

theorem forwardMomentsStartExp_le_quarter (κ : ℝ) : forwardMomentsStartExp κ ≤ κ / 4 :=
  min_le_left _ _

theorem forwardMomentsExp_pos {κ : ℝ} (hκ : 0 < κ) : 0 < forwardMomentsExp κ := by
  unfold forwardMomentsExp
  have := forwardMomentsStartExp_pos hκ
  positivity

theorem forwardMomentsStartConst_two_le (κ : ℝ) : 2 ≤ forwardMomentsStartConst κ := le_max_left _ _

theorem forwardMomentsStartConst_four_div_le (κ : ℝ) : 4 / κ ≤ forwardMomentsStartConst κ :=
  le_max_right _ _

theorem forwardMomentsConst_pos (κ : ℝ) : 0 < forwardMomentsConst κ :=
  lt_of_lt_of_le (by linarith [forwardMomentsStartConst_two_le κ]) (le_max_left _ _)

theorem forwardMomentsTauStar_pos {κ : ℝ} (hκ : 0 < κ) : 0 < forwardMomentsTauStar κ :=
  Real.log_pos (by have : 0 < min (κ / 2) 1 := lt_min (by linarith) one_pos; linarith)

/-- For `τ ≤ τ_*`: `e^τ ≤ 1 + min(κ/2, 1)`. -/
theorem exp_le_of_le_forwardMomentsTauStar {κ τ : ℝ} (hκ : 0 < κ)
    (hτ : τ ≤ forwardMomentsTauStar κ) : Real.exp τ ≤ 1 + min (κ / 2) 1 :=
  (Real.le_log_iff_exp_le (by have : 0 < min (κ / 2) 1 := lt_min (by linarith) one_pos; linarith)).1 hτ

theorem forwardMomentsTauStar_le_log_two {κ : ℝ} (hκ : 0 < κ) :
    forwardMomentsTauStar κ ≤ Real.log 2 := by
  unfold forwardMomentsTauStar
  have h := min_le_right (κ / 2) 1
  have h0 : 0 < min (κ / 2) 1 := lt_min (by linarith) one_pos
  exact Real.log_le_log (by linarith) (by linarith)

/-! ### Elementary tilt estimate -/

/-- Sign of the quadratic term and Young's inequality (manuscript: `c Θ + Φ ≤ κ Θ + C |Δ|²`): for
`1 ≤ v`, `v - 1 ≤ κ/2`, `v ≤ 2` and `c₀ ≤ κ/4`,
`Φ + c₀ Θ ≤ κ Θ + 4 |Δ|²/κ`. -/
theorem forwardTilt_pointwise
    {κ c₀ v : ℝ} (hκ : 0 < κ) (hc₀κ : c₀ ≤ κ / 4) (hv1 : 1 ≤ v)
    (hvκ : v - 1 ≤ κ / 2) (hv2 : v ≤ 2) (r Δ u : EuclideanSpace ℝ ι) :
    channelEulerExponent v r Δ u + c₀ * eulerTiltStatistic r u ≤
      κ * eulerTiltStatistic r u + 4 * ‖Δ‖ ^ 2 / κ := by
  unfold channelEulerExponent eulerTiltStatistic
  have hv0 : 0 ≤ v := by linarith
  have hin : ⟪(v - 1) • r + v • Δ, u⟫ = (v - 1) * ⟪r, u⟫ + v * ⟪Δ, u⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : (v - 1) * ⟪r, u⟫ ≤ (v - 1) * |⟪r, u⟫| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
  have h2 : v * ⟪Δ, u⟫ ≤ v * (‖Δ‖ * ‖u‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hv0
  have h3 : v * (‖Δ‖ * ‖u‖) ≤ κ / 2 * ‖u‖ ^ 2 + (v * ‖Δ‖) ^ 2 / (2 * κ) := by
    have h := sq_nonneg (κ * ‖u‖ - v * ‖Δ‖)
    rw [← sub_nonneg]
    have : κ / 2 * ‖u‖ ^ 2 + (v * ‖Δ‖) ^ 2 / (2 * κ) - v * (‖Δ‖ * ‖u‖) =
        (κ * ‖u‖ - v * ‖Δ‖) ^ 2 / (2 * κ) := by field_simp; ring
    rw [this]
    positivity
  have h4 : (v * ‖Δ‖) ^ 2 / (2 * κ) ≤ 2 * ‖Δ‖ ^ 2 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have : (v * ‖Δ‖) ^ 2 ≤ 4 * ‖Δ‖ ^ 2 := by
      rw [mul_pow]
      have hv4 : v ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hv4 (sq_nonneg _)
    nlinarith [sq_nonneg ‖Δ‖]
  have h5 : 0 ≤ (v ^ 2 - 1) * ‖u‖ ^ 2 / 2 := by
    have : 0 ≤ v ^ 2 - 1 := by nlinarith
    positivity
  have hb := abs_nonneg ⟪r, u⟫
  have hn := sq_nonneg ‖u‖
  have e1 : (v - 1) * |⟪r, u⟫| ≤ κ / 2 * |⟪r, u⟫| := mul_le_mul_of_nonneg_right hvκ hb
  have e2 : c₀ * |⟪r, u⟫| ≤ κ / 4 * |⟪r, u⟫| := mul_le_mul_of_nonneg_right hc₀κ hb
  have e3 : c₀ * ‖u‖ ^ 2 ≤ κ / 4 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hc₀κ hn
  have e4 : 4 * ‖Δ‖ ^ 2 / κ = 2 * (2 * ‖Δ‖ ^ 2 / κ) := by ring
  have e5 : 0 ≤ ‖Δ‖ ^ 2 / κ := by positivity
  rw [hin]
  have k1 := mul_nonneg hκ.le hb
  have k2 := mul_nonneg hκ.le hn
  have e6 : 4 * ‖Δ‖ ^ 2 / κ = 4 * (‖Δ‖ ^ 2 / κ) := by ring
  have e7 : 2 * ‖Δ‖ ^ 2 / κ = 2 * (‖Δ‖ ^ 2 / κ) := by ring
  have e8 : κ * (‖u‖ ^ 2 + |⟪r, u⟫|) = κ * ‖u‖ ^ 2 + κ * |⟪r, u⟫| := by ring
  have e9 : c₀ * (‖u‖ ^ 2 + |⟪r, u⟫|) = c₀ * ‖u‖ ^ 2 + c₀ * |⟪r, u⟫| := by ring
  rw [e6, e8, e9]
  rw [e7] at h4
  linarith

/-! ### The partition function: Jensen lower bound -/

theorem forward_normSq_le_statistic (s : ℝ) (z y : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ≤ channelExpMomentStatistic prior s z y := by
  unfold channelExpMomentStatistic eulerTiltStatistic
  linarith [abs_nonneg ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫]

/-- Centering and Jensen: `𝒵 = E_s e^Φ ≥ exp(-3K₀/4)` for `1 ≤ v = e^τ`, `v - 1 ≤ κ/2`, `v ≤ 2`.  The exponent
is `-(v²-1)/2 · E|U|²` with `E|U|² ≤ E Θ ≤ K₀/κ`; no smallness of `τ K₀` is used. -/
theorem forwardPartition_ge (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ : ℝ} (hκ : 0 < κ)
    (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ) (hvκ : Real.exp τ - 1 ≤ κ / 2)
    (hv2 : Real.exp τ ≤ 2) :
    Real.exp (-(3 * K₀ / 4)) ≤
      ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂Channel.posterior prior s z := by
  set ν := Channel.posterior prior s z with hν
  set U := Channel.posteriorFluctuation prior s z with hU
  set r := z - Channel.posteriorMean prior s z with hr
  set v := Real.exp τ with hv
  have hv1 : 1 ≤ v := Real.one_le_exp hτ0
  obtain ⟨hΘi, hΘm⟩ := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic (prior := prior) s z)
    (channelExpMomentStatistic_nonneg (prior := prior) s z) hκ hm.1 hm.2
  have hUm : Measurable U := measurable_posteriorFluctuation s z
  have hUi : Integrable U ν := integrable_channelComplexTilt_signal prior s z
  have hU2i : Integrable (fun y => ‖U y‖ ^ 2) ν :=
    hΘi.mono' (hUm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact forward_normSq_le_statistic prior s z y)
  have hU2le : (∫ y, ‖U y‖ ^ 2 ∂ν) ≤ K₀ / κ :=
    (integral_mono hU2i hΘi (fun y => forward_normSq_le_statistic prior s z y)).trans hΘm
  have hU2nn : 0 ≤ ∫ y, ‖U y‖ ^ 2 ∂ν := integral_nonneg (fun y => sq_nonneg _)
  have hΦeq : (fun y => channelEulerTiltExponent prior s τ z Δ y) =
      fun y => ⟪(v - 1) • r + v • Δ, U y⟫ - (v ^ 2 - 1) / 2 * ‖U y‖ ^ 2 := by
    funext y
    simp only [channelEulerTiltExponent, channelEulerExponent, hv, hr, hU]
    ring
  have hΦi : Integrable (fun y => channelEulerTiltExponent prior s τ z Δ y) ν := by
    rw [hΦeq]
    exact (hUi.const_inner _).sub (hU2i.const_mul _)
  have hint : (∫ y, channelEulerTiltExponent prior s τ z Δ y ∂ν) =
      -((v ^ 2 - 1) / 2 * ∫ y, ‖U y‖ ^ 2 ∂ν) := by
    rw [hΦeq, integral_sub (hUi.const_inner _) (hU2i.const_mul _), integral_inner hUi,
      integral_const_mul]
    rw [hU, integral_channelComplexTilt_signal]
    simp
  have hJ := exp_integral_le_integral_exp_real _ hΦi
    (integrable_exp_channelEulerTiltExponent prior s τ z Δ)
  refine le_trans (Real.exp_le_exp.mpr ?_) hJ
  rw [hint]
  have h1 : (v ^ 2 - 1) / 2 ≤ 3 * κ / 4 := by nlinarith
  have h2 : (v ^ 2 - 1) / 2 * ∫ y, ‖U y‖ ^ 2 ∂ν ≤ 3 * κ / 4 * (K₀ / κ) :=
    mul_le_mul h1 hU2le hU2nn (by positivity)
  have h3 : 3 * κ / 4 * (K₀ / κ) = 3 * K₀ / 4 := by field_simp
  linarith

/-! ### Exponential moment of the starting-point statistic under the later posterior -/

/-- Step 3 of the manuscript proof: the starting-point statistic `Θ = |U|² + |r·U|` has an exponential
moment of exponent `c₀ ≤ κ/4` under `ν_{s+τ,x}`, `x = z + (e^τ - 1) m_s + Δ`, with budget
`C₁ (K₀ + |Δ|²)`, `C₁ = forwardMomentsStartConst κ`. -/
theorem forward_startStatistic_moment (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ c₀ : ℝ}
    (hκ : 0 < κ) (hK₀ : 0 ≤ K₀) (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ forwardMomentsTauStar κ) (hc₀κ : c₀ ≤ κ / 4) :
    Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≤
      Real.exp (forwardMomentsStartConst κ * (K₀ + ‖Δ‖ ^ 2)) := by
  have hve := exp_le_of_le_forwardMomentsTauStar hκ hτ
  have hvκ : Real.exp τ - 1 ≤ κ / 2 := by linarith [min_le_left (κ / 2) 1]
  have hv2 : Real.exp τ ≤ 2 := by linarith [min_le_right (κ / 2) 1]
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  set ν := Channel.posterior prior s z with hν
  set Z := ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂ν with hZdef
  have hZ := forwardPartition_ge prior s τ z Δ hκ hm hτ0 hvκ hv2
  have hZpos : 0 < Z := channelEuler_partition_pos prior s τ z Δ
  set Hc := channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) with hHc
  have hnorm (y : EuclideanSpace ℝ ι) :
      ‖Hc y‖ = Real.exp (channelEulerTiltExponent prior s τ z Δ y) / Z := by
    rw [hHc, channelComplexTiltDensity_real, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hZpos.le)
  set d := ‖Δ‖ with hd
  set A := Real.exp (4 * d ^ 2 / κ) / Z with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt (y : EuclideanSpace ℝ ι) : ‖Hc y‖ * Real.exp (c₀ * channelExpMomentStatistic prior s z y) ≤
      A * Real.exp (κ * channelExpMomentStatistic prior s z y) := by
    rw [hnorm, hA, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hZpos.le
    apply Real.exp_le_exp.mpr
    have h := forwardTilt_pointwise (κ := κ) (c₀ := c₀) (v := Real.exp τ) hκ hc₀κ hv1 hvκ hv2
      (z - Channel.posteriorMean prior s z) Δ (Channel.posteriorFluctuation prior s z y)
    have e1 : channelEulerTiltExponent prior s τ z Δ y =
        channelEulerExponent (Real.exp τ) (z - Channel.posteriorMean prior s z) Δ
          (Channel.posteriorFluctuation prior s z y) := rfl
    have e2 : channelExpMomentStatistic prior s z y =
        eulerTiltStatistic (z - Channel.posteriorMean prior s z)
          (Channel.posteriorFluctuation prior s z y) := rfl
    rw [e1, e2, ← hd] at *
    linarith
  have hmeasH : Measurable Hc := measurable_channelComplexTiltDensity prior s z _
  have hmeasT : Measurable (fun y => ‖Hc y‖ * Real.exp (c₀ * channelExpMomentStatistic prior s z y)) :=
    hmeasH.norm.mul ((measurable_channelExpMomentStatistic s z).const_mul c₀).exp
  have hi : Integrable (fun y => ‖Hc y‖ * Real.exp (c₀ * channelExpMomentStatistic prior s z y)) ν :=
    (hm.1.const_mul A).mono' hmeasT.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
      exact hpt y)
  have hbound : (∫ y, ‖Hc y‖ * Real.exp (c₀ * channelExpMomentStatistic prior s z y) ∂ν) ≤
      Real.exp (forwardMomentsStartConst κ * (K₀ + ‖Δ‖ ^ 2)) := by
    calc _ ≤ ∫ y, A * Real.exp (κ * channelExpMomentStatistic prior s z y) ∂ν :=
          integral_mono hi (hm.1.const_mul A) hpt
      _ = A * ∫ y, Real.exp (κ * channelExpMomentStatistic prior s z y) ∂ν := integral_const_mul _ _
      _ ≤ A * Real.exp K₀ := mul_le_mul_of_nonneg_left hm.2 hA0
      _ ≤ Real.exp (4 * d ^ 2 / κ + 3 * K₀ / 4) * Real.exp K₀ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          rw [hA, Real.exp_add]
          have : Real.exp (3 * K₀ / 4) = (Real.exp (-(3 * K₀ / 4)))⁻¹ := by
            rw [Real.exp_neg, inv_inv]
          rw [this, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          exact inv_anti₀ (Real.exp_pos _) hZ
      _ = Real.exp (4 * d ^ 2 / κ + 3 * K₀ / 4 + K₀) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have h1 := forwardMomentsStartConst_two_le κ
          have h2 := forwardMomentsStartConst_four_div_le κ
          have h3 : 4 * d ^ 2 / κ = (4 / κ) * d ^ 2 := by ring
          have h4 : (4 / κ) * d ^ 2 ≤ forwardMomentsStartConst κ * d ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          have h5 : 2 * K₀ ≤ forwardMomentsStartConst κ * K₀ := mul_le_mul_of_nonneg_right h1 hK₀
          rw [hd] at h3 h4
          nlinarith
  exact real_tilt_exp_moment_of_weighted (prior := prior) s τ z Δ Hc hHc hi hbound

/-! ### Jensen for the mean offset -/

/-- Step 4: an exponential moment of the starting-point statistic under `ν_{t,x}` bounds the mean offset
`ζ = e^{s-t} m_t(x) - m_s(z) = E_{ν_{t,x}} U`: `|ζ|² ≤ K/c₀`. -/
theorem forward_meanOffset_sq_le (s t : ℝ) (z x : EuclideanSpace ℝ ι) {c₀ K : ℝ} (hc₀ : 0 < c₀)
    (hexp : Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior t x))
    (hmom : (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t x) ≤ Real.exp K) :
    ‖testedMeanOffset prior s z t x‖ ^ 2 ≤ K / c₀ := by
  set ν := Channel.posterior prior t x with hν
  set U := Channel.posteriorFluctuation prior s z with hU
  obtain ⟨hΘi, hΘm⟩ := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic (prior := prior) s z)
    (channelExpMomentStatistic_nonneg (prior := prior) s z) hc₀ hexp hmom
  have hUm : Measurable U := measurable_posteriorFluctuation s z
  have hUL2 : MemLp U 2 ν := memLp_posteriorFluctuation_posterior s z t x
  have hUi : Integrable U ν := hUL2.integrable (by norm_num)
  have hU2i : Integrable (fun y => ‖U y‖ ^ 2) ν :=
    hΘi.mono' (hUm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact forward_normSq_le_statistic prior s z y)
  have hmean : (∫ y, U y ∂ν) = testedMeanOffset prior s z t x := by
    have hsi : Integrable (fun y : EuclideanSpace ℝ ι => Real.exp s • y) ν :=
      (memLp_signal_posterior prior s t x).integrable (by norm_num)
    have h1 : (∫ y, U y ∂ν) = (∫ y, Real.exp s • y ∂ν) - Channel.posteriorMean prior s z := by
      simp only [hU, Channel.posteriorFluctuation]
      rw [integral_sub hsi (integrable_const _)]
      simp
    rw [h1, hν, integral_signal_posterior]
    rfl
  rw [← hmean]
  exact (norm_sq_integral_le_integral_norm_sq_vec hUi hU2i).trans
    ((integral_mono hU2i hΘi (fun y => forward_normSq_le_statistic prior s z y)).trans hΘm)

/-! ### The lemma -/

/-- **`lem:forward-posterior-moments`** (manuscript v3), deterministic and with explicit constants.

Let `PosteriorExpMoment prior s z κ K₀` (the exponential moment `E_{ν_{s,z}} exp{κ(|U|² + |r·U|)} ≤ e^{K₀}`,
`U = e^sX₀ - m_s(z)`, `r = r_s(z)`), `κ > 0`, `K₀ ≥ 0` (this covers the manuscript's `K₀ ≥ 1`).  For `0 ≤ τ ≤ τ_*(κ)`
and every real `Δ`, at `x = z + (e^τ - 1) m_s(z) + Δ` (`channelEulerPoint`), with `c = forwardMomentsExp κ`,
`C = forwardMomentsConst κ`:

1. `|m_{s+τ}(x) - e^τ m_s(z)| ≤ C √(K₀ + |Δ|²)`;
2. `PosteriorExpMoment prior (s+τ) x c (C (K₀ + |Δ|²))` (own-centred exponential moment);
3. `E_{ν_{s+τ,x}} exp{c(|U|² + |r·U|)} ≤ exp{C (K₀ + |Δ|²)}` (starting-point statistic, with integrability).

No smallness of `τ K₀` or `Δ` is assumed. -/
theorem forwardPosteriorMoments (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ : ℝ} (hκ : 0 < κ)
    (hK₀ : 0 ≤ K₀) (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ forwardMomentsTauStar κ) :
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z‖ ≤
      forwardMomentsConst κ * Real.sqrt (K₀ + ‖Δ‖ ^ 2) ∧
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (forwardMomentsExp κ)
      (forwardMomentsConst κ * (K₀ + ‖Δ‖ ^ 2)) ∧
    Integrable (fun y => Real.exp (forwardMomentsExp κ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∫ y, Real.exp (forwardMomentsExp κ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≤
      Real.exp (forwardMomentsConst κ * (K₀ + ‖Δ‖ ^ 2)) := by
  set c₀ := forwardMomentsStartExp κ with hc₀
  set C₁ := forwardMomentsStartConst κ with hC₁
  set C := forwardMomentsConst κ with hC
  have hc₀pos : 0 < c₀ := forwardMomentsStartExp_pos hκ
  have hc₀1 : c₀ ≤ 1 := forwardMomentsStartExp_le_one κ
  have hC₁2 : 2 ≤ C₁ := forwardMomentsStartConst_two_le κ
  have hCge1 : 3 * C₁ + 1 ≤ C := le_max_left _ _
  have hCge2 : 2 * Real.sqrt (C₁ / c₀) ≤ C := le_max_right _ _
  set K := C₁ * (K₀ + ‖Δ‖ ^ 2) with hK
  have hKnn : 0 ≤ K := by positivity
  obtain ⟨hI, hB⟩ := forward_startStatistic_moment prior s τ z Δ hκ hK₀ hm hτ0 hτ
    (forwardMomentsStartExp_le_quarter κ)
  have hv2 : Real.exp τ ≤ 2 := by
    have := exp_le_of_le_forwardMomentsTauStar hκ hτ
    linarith [min_le_right (κ / 2) 1]
  have hdisp : channelPosteriorPairDisplacement prior s (s + τ) z (channelEulerPoint prior s τ z Δ) = Δ := by
    unfold channelPosteriorPairDisplacement channelEulerPoint
    rw [add_sub_cancel_left]
    abel
  have hrec := posteriorExpMoment_of_common_centre prior s (s + τ) z
    (channelEulerPoint prior s τ z Δ) hc₀pos hc₀1 hKnn (by linarith)
    (by rwa [add_sub_cancel_left]) (by rw [hdisp]) hI hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hζ := forward_meanOffset_sq_le prior s (s + τ) z (channelEulerPoint prior s τ z Δ) hc₀pos hI hB
    set ζt := testedMeanOffset prior s z (s + τ) (channelEulerPoint prior s τ z Δ) with hζt
    have hzeq : Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z = Real.exp τ • ζt := by
      simp only [hζt, testedMeanOffset]
      rw [smul_sub, smul_smul, ← Real.exp_add]
      have : τ + (s - (s + τ)) = 0 := by ring
      rw [this]
      simp
    rw [hzeq, norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
    have hn : ‖ζt‖ ≤ Real.sqrt (K / c₀) := by
      have := Real.abs_le_sqrt hζ
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    have hs : Real.sqrt (K / c₀) = Real.sqrt (C₁ / c₀) * Real.sqrt (K₀ + ‖Δ‖ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hK]; ring
    calc Real.exp τ * ‖ζt‖ ≤ 2 * Real.sqrt (K / c₀) :=
          mul_le_mul hv2 hn (norm_nonneg _) (by norm_num)
      _ = (2 * Real.sqrt (C₁ / c₀)) * Real.sqrt (K₀ + ‖Δ‖ ^ 2) := by rw [hs]; ring
      _ ≤ C * Real.sqrt (K₀ + ‖Δ‖ ^ 2) := mul_le_mul_of_nonneg_right hCge2 (Real.sqrt_nonneg _)
  · have h := hrec.mono_budget (D' := C * (K₀ + ‖Δ‖ ^ 2)) (by
      rw [hK]
      nlinarith [sq_nonneg ‖Δ‖])
    exact h
  · have hcle : forwardMomentsExp κ ≤ c₀ := by
      have : forwardMomentsExp κ = c₀ / 12 := rfl
      linarith
    refine hI.mono' ((measurable_channelExpMomentStatistic s z).const_mul _).exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcle
      (channelExpMomentStatistic_nonneg (prior := prior) s z y))
  · have hcle : forwardMomentsExp κ ≤ c₀ := by
      have : forwardMomentsExp κ = c₀ / 12 := rfl
      linarith
    have hi' : Integrable (fun y => Real.exp (forwardMomentsExp κ *
        channelExpMomentStatistic prior s z y)) (Channel.posterior prior (s + τ)
          (channelEulerPoint prior s τ z Δ)) := by
      refine hI.mono' ((measurable_channelExpMomentStatistic s z).const_mul _).exp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcle
        (channelExpMomentStatistic_nonneg (prior := prior) s z y))
    refine (integral_mono hi' hI (fun y => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcle
      (channelExpMomentStatistic_nonneg (prior := prior) s z y)))).trans (hB.trans ?_)
    apply Real.exp_le_exp.mpr
    have e : forwardMomentsStartConst κ = C₁ := rfl
    rw [e]
    have hnn : 0 ≤ K₀ + ‖Δ‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (by linarith : 0 ≤ C - C₁) hnn]

/-! ### The corollary used by `lem:propagation` -/

/-- **Moments at a nominal point before its test** (`lem:propagation`, paragraph "Moments before a pending
test").  Start from the exponential moment `PosteriorExpMoment prior s z κ K₀` with `K₀ ≤ A d₁`, `d₁ ≥ 1`
(the starting moment event), and let `x = z + (e^τ - 1) m_s(z) + Δ` with `0 ≤ τ ≤ 3h`,
`3h ≤ τ_*(κ)` and `|Δ| ≤ 1`.  Then, for `c = forwardMomentsExp κ`, `C = forwardMomentsConst κ`:

* the own-centred exponential moment holds at `(s+τ, x)` with budget `C (A+1) d₁`;
* for every cached estimate `m̂` with `|m̂ - m_s(z)| ≤ E`,
  `|m_{s+τ}(x) - e^τ m̂| ≤ C √((A+1) d₁) + 2E`, where `e^τ m̂ = m̂_u^cache` is the deterministic rescaling
  of the cached posterior mean estimate.

The same statement applies at the exact counterpart (take any `Δ` with `|Δ| ≤ 1`). -/
theorem forwardMoments_nominal (s τ h : ℝ) (z Δ mhat : EuclideanSpace ℝ ι)
    {κ K₀ A d₁ E : ℝ} (hκ : 0 < κ) (hd₁ : 1 ≤ d₁) (hK₀ : 0 ≤ K₀) (hKA : K₀ ≤ A * d₁)
    (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hΔ : ‖Δ‖ ≤ 1)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (forwardMomentsExp κ)
      (forwardMomentsConst κ * (A + 1) * d₁) ∧
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) - Real.exp τ • mhat‖ ≤
      forwardMomentsConst κ * Real.sqrt ((A + 1) * d₁) + 2 * E := by
  have hτ : τ ≤ forwardMomentsTauStar κ := hτh.trans h3
  obtain ⟨h1, h2, -, -⟩ := forwardPosteriorMoments prior s τ z Δ hκ hK₀ hm hτ0 hτ
  have hC := (forwardMomentsConst_pos κ).le
  have hΔ2 : ‖Δ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Δ]
  have hbud : K₀ + ‖Δ‖ ^ 2 ≤ (A + 1) * d₁ := by nlinarith
  refine ⟨?_, ?_⟩
  · refine h2.mono_budget ?_
    calc forwardMomentsConst κ * (K₀ + ‖Δ‖ ^ 2) ≤ forwardMomentsConst κ * ((A + 1) * d₁) :=
          mul_le_mul_of_nonneg_left hbud hC
      _ = forwardMomentsConst κ * (A + 1) * d₁ := by ring
  · have hv2 : Real.exp τ ≤ 2 := by
      have := exp_le_of_le_forwardMomentsTauStar hκ hτ
      linarith [min_le_right (κ / 2) 1]
    have hsplit : Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • mhat =
        (Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
          Real.exp τ • Channel.posteriorMean prior s z) +
        Real.exp τ • (Channel.posteriorMean prior s z - mhat) := by
      module
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbud) hC)
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le, norm_sub_rev]
      have hE : 0 ≤ E := (norm_nonneg _).trans hcache
      calc Real.exp τ * ‖mhat - Channel.posteriorMean prior s z‖ ≤ 2 * E :=
          mul_le_mul hv2 hcache (norm_nonneg _) (by norm_num)

/-- Arithmetic margin of `lem:propagation`: if `E ≤ √d₁` and `d₂ ≥ 4 (C √(A+1) + 2)² d₁`, then
`C √((A+1) d₁) + 2E ≤ √d₂ / 2` (the manuscript's `d₂ = 𝔏₂ d₁` with `𝔏₂` large). -/
theorem forwardMoments_margin {κ A d₁ d₂ E : ℝ} (hA : 0 ≤ A) (hE : E ≤ Real.sqrt d₁)
    (hd₂ : 4 * (forwardMomentsConst κ * Real.sqrt (A + 1) + 2) ^ 2 * d₁ ≤ d₂) :
    forwardMomentsConst κ * Real.sqrt ((A + 1) * d₁) + 2 * E ≤ Real.sqrt d₂ / 2 := by
  have hC := (forwardMomentsConst_pos κ).le
  set M := forwardMomentsConst κ * Real.sqrt (A + 1) + 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hsq : Real.sqrt ((A + 1) * d₁) = Real.sqrt (A + 1) * Real.sqrt d₁ :=
    Real.sqrt_mul (by linarith) _
  have h1 : forwardMomentsConst κ * Real.sqrt ((A + 1) * d₁) + 2 * E ≤ M * Real.sqrt d₁ := by
    rw [hsq, hM]
    nlinarith [Real.sqrt_nonneg d₁]
  have h2 : 2 * M * Real.sqrt d₁ ≤ Real.sqrt d₂ := by
    have : Real.sqrt (4 * M ^ 2 * d₁) = 2 * M * Real.sqrt d₁ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hd₂
  linarith

end SqrtDiffusion.Posterior
