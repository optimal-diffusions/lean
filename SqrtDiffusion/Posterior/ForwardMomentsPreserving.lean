import SqrtDiffusion.Posterior.ForwardMoments

/-!
# Exponent-preserving forward posterior moments (T5, v3 `lem:forward-posterior-moments`, sharp form)

Same setting as `ForwardMoments`: `ν = ν_{s,z}`, `U = e^sX₀ - m_s(z)`, `r = r_s(z)`, `Θ_s = |U|² + |r·U|`,
`E_ν exp(κ Θ_s) ≤ e^{K₀}`, `v = e^τ`, `x = z + (v-1) m_s(z) + Δ`, `ν' = ν_{s+τ,x}` with density `e^Φ/𝒵`
with respect to `ν`.

The older `forwardPosteriorMoments` returns the exponent `min(κ/4,1)/12`.  Here the exponent is
`θ' = c₀ / (v² (1+e)²)` with any `0 < c₀ < κ`, `v - 1 ≤ κ - c₀` and any `e > 0` (in the sampler `v² - 1` is
negligible, so `θ' ≈ c₀/(1+e)²`), at the level `fpLevel`.  See `docs/implementation/T5-forward-preserving.md`.

Steps (all formalized here): sharp Jensen bound for the partition function (`forwardPartition_ge_sharp`),
pointwise tilt inequality at exponent `c₀` (`forwardTilt_pointwise_sharp`), exponential moment of the
starting-point statistic under `ν'` (`forward_startStatistic_moment_sharp`), the pointwise recentering inequality
(`sharpRecentre_pointwise`) and the sharp recentering lemma (`posteriorExpMoment_of_common_centre_sharp`).
-/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Explicit constants -/

/-- Level of the starting-point statistic under the later posterior:
`K₁ = K₀ (1 + (v²-1)/(2κ)) + v² |Δ|² / (4(κ-c₀))`. -/
def fpStartLevel (κ c₀ v K₀ Δsq : ℝ) : ℝ :=
  K₀ * (1 + (v ^ 2 - 1) / (2 * κ)) + v ^ 2 * Δsq / (4 * (κ - c₀))

/-- Multiplier of the recentering: `M(e) = 1 + 1/e + 1/(2e(1+e)²) + 1/(1+e)²`. -/
def fpMult (e : ℝ) : ℝ := 1 + 1 / e + 1 / (2 * e * (1 + e) ^ 2) + 1 / (1 + e) ^ 2

/-- The own-centred exponent at the later point: `θ' = c₀ / (v² (1+e)²)`. -/
def fpExp (c₀ v e : ℝ) : ℝ := c₀ / (v ^ 2 * (1 + e) ^ 2)

/-- The own-centred level at the later point: `K = M(e) K₁ + c₀ |Δ|² / (2e)`. -/
def fpLevel (κ c₀ v e K₀ Δsq : ℝ) : ℝ :=
  fpMult e * fpStartLevel κ c₀ v K₀ Δsq + c₀ * Δsq / (2 * e)

theorem fpMult_nonneg {e : ℝ} (he : 0 < e) : 0 ≤ fpMult e := by
  unfold fpMult; positivity

theorem fpStartLevel_nonneg {κ c₀ v K₀ Δsq : ℝ} (hκ : 0 < κ) (hc : c₀ < κ) (hK : 0 ≤ K₀)
    (hv : 1 ≤ v) (hΔ : 0 ≤ Δsq) : 0 ≤ fpStartLevel κ c₀ v K₀ Δsq := by
  unfold fpStartLevel
  have h1 : 0 ≤ v ^ 2 - 1 := by nlinarith
  have h2 : 0 < κ - c₀ := by linarith
  positivity

theorem fpExp_pos {c₀ v e : ℝ} (hc : 0 < c₀) (hv : 1 ≤ v) (he : 0 < e) : 0 < fpExp c₀ v e := by
  unfold fpExp
  have : 0 < v := by linarith
  positivity

/-! ### Pointwise tilt estimate at exponent `c₀ < κ` -/

/-- `Φ + c₀ Θ ≤ κ Θ + v²|Δ|²/(4(κ-c₀))` for `1 ≤ v`, `v - 1 ≤ κ - c₀`, `c₀ < κ`. -/
theorem forwardTilt_pointwise_sharp
    {κ c₀ v : ℝ} (hcκ : c₀ < κ) (hv1 : 1 ≤ v) (hvκ : v - 1 ≤ κ - c₀)
    (r Δ u : EuclideanSpace ℝ ι) :
    channelEulerExponent v r Δ u + c₀ * eulerTiltStatistic r u ≤
      κ * eulerTiltStatistic r u + v ^ 2 * ‖Δ‖ ^ 2 / (4 * (κ - c₀)) := by
  unfold channelEulerExponent eulerTiltStatistic
  have hv0 : 0 ≤ v := by linarith
  have hg : 0 < κ - c₀ := by linarith
  have hin : ⟪(v - 1) • r + v • Δ, u⟫ = (v - 1) * ⟪r, u⟫ + v * ⟪Δ, u⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : (v - 1) * ⟪r, u⟫ ≤ (κ - c₀) * |⟪r, u⟫| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hvκ (abs_nonneg _))
  have h2 : v * ⟪Δ, u⟫ ≤ v * (‖Δ‖ * ‖u‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hv0
  have h3 : v * (‖Δ‖ * ‖u‖) ≤ (κ - c₀) * ‖u‖ ^ 2 + v ^ 2 * ‖Δ‖ ^ 2 / (4 * (κ - c₀)) := by
    rw [← sub_nonneg]
    have : (κ - c₀) * ‖u‖ ^ 2 + v ^ 2 * ‖Δ‖ ^ 2 / (4 * (κ - c₀)) - v * (‖Δ‖ * ‖u‖) =
        (2 * (κ - c₀) * ‖u‖ - v * ‖Δ‖) ^ 2 / (4 * (κ - c₀)) := by field_simp; ring
    rw [this]
    positivity
  have h5 : 0 ≤ (v ^ 2 - 1) * ‖u‖ ^ 2 / 2 := by
    have : 0 ≤ v ^ 2 - 1 := by nlinarith
    positivity
  rw [hin]
  nlinarith [h1, h2, h3, h5, abs_nonneg ⟪r, u⟫, sq_nonneg ‖u‖]

/-! ### The partition function: sharp Jensen lower bound -/

/-- `𝒵 = E_s e^Φ ≥ exp(-(v²-1) K₀/(2κ))` for `1 ≤ v = e^τ`. -/
theorem forwardPartition_ge_sharp (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ : ℝ} (hκ : 0 < κ)
    (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ) :
    Real.exp (-((Real.exp τ ^ 2 - 1) * K₀ / (2 * κ))) ≤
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
  have h1 : 0 ≤ (v ^ 2 - 1) / 2 := by nlinarith
  have h2 : (v ^ 2 - 1) / 2 * ∫ y, ‖U y‖ ^ 2 ∂ν ≤ (v ^ 2 - 1) / 2 * (K₀ / κ) :=
    mul_le_mul_of_nonneg_left hU2le h1
  have h3 : (v ^ 2 - 1) / 2 * (K₀ / κ) = (v ^ 2 - 1) * K₀ / (2 * κ) := by field_simp
  linarith


/-! ### Exponential moment of the starting-point statistic under the later posterior -/

/-- The starting-point statistic `Θ_s` has the exponential moment of exponent `c₀ < κ` under
`ν_{s+τ,x}`, `x = z + (e^τ - 1) m_s + Δ`, at the level `K₁ = fpStartLevel κ c₀ v K₀ |Δ|²`. -/
theorem forward_startStatistic_moment_sharp (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ K₀ c₀ : ℝ}
    (hκ : 0 < κ) (hm : PosteriorExpMoment prior s z κ K₀) (hτ0 : 0 ≤ τ)
    (hcκ : c₀ < κ) (hv : Real.exp τ - 1 ≤ κ - c₀) :
    Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≤
      Real.exp (fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2)) := by
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  have hg : 0 < κ - c₀ := by linarith
  set ν := Channel.posterior prior s z with hν
  set Z := ∫ y, Real.exp (channelEulerTiltExponent prior s τ z Δ y) ∂ν with hZdef
  have hZ := forwardPartition_ge_sharp prior s τ z Δ hκ hm hτ0
  have hZpos : 0 < Z := channelEuler_partition_pos prior s τ z Δ
  set Hc := channelComplexTiltDensity prior s z (channelComplexRealParameter τ Δ) with hHc
  have hnorm (y : EuclideanSpace ℝ ι) :
      ‖Hc y‖ = Real.exp (channelEulerTiltExponent prior s τ z Δ y) / Z := by
    rw [hHc, channelComplexTiltDensity_real, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hZpos.le)
  set d := ‖Δ‖ with hd
  set Dc := Real.exp τ ^ 2 * d ^ 2 / (4 * (κ - c₀)) with hDc
  set A := Real.exp Dc / Z with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt (y : EuclideanSpace ℝ ι) : ‖Hc y‖ * Real.exp (c₀ * channelExpMomentStatistic prior s z y) ≤
      A * Real.exp (κ * channelExpMomentStatistic prior s z y) := by
    rw [hnorm, hA, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hZpos.le
    apply Real.exp_le_exp.mpr
    have h := forwardTilt_pointwise_sharp (κ := κ) (c₀ := c₀) (v := Real.exp τ) hcκ hv1 hv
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
      Real.exp (fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2)) := by
    calc _ ≤ ∫ y, A * Real.exp (κ * channelExpMomentStatistic prior s z y) ∂ν :=
          integral_mono hi (hm.1.const_mul A) hpt
      _ = A * ∫ y, Real.exp (κ * channelExpMomentStatistic prior s z y) ∂ν := integral_const_mul _ _
      _ ≤ A * Real.exp K₀ := mul_le_mul_of_nonneg_left hm.2 hA0
      _ ≤ Real.exp (Dc + (Real.exp τ ^ 2 - 1) * K₀ / (2 * κ)) * Real.exp K₀ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          rw [hA, Real.exp_add]
          have : Real.exp ((Real.exp τ ^ 2 - 1) * K₀ / (2 * κ)) =
              (Real.exp (-((Real.exp τ ^ 2 - 1) * K₀ / (2 * κ))))⁻¹ := by
            rw [Real.exp_neg, inv_inv]
          rw [this, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          exact inv_anti₀ (Real.exp_pos _) hZ
      _ = Real.exp (Dc + (Real.exp τ ^ 2 - 1) * K₀ / (2 * κ) + K₀) := (Real.exp_add _ _).symm
      _ = _ := by
          congr 1
          unfold fpStartLevel
          rw [hDc, hd]
          ring
  exact real_tilt_exp_moment_of_weighted (prior := prior) s τ z Δ Hc hHc hi hbound


/-! ### Pointwise recentering inequality -/

/-- Real recentering estimate with explicit constants: for `1 ≤ v` and `e > 0`,
`Θ' ≤ v²(1+e)²|U|² + v|r·U| + v²((1+e)²/e + 1/(2e))|w|² + |Δ|²/(2e) + v|r·w|`, where
`Θ' = |v U - v w|² + |(r + Δ - v w)·(v U - v w)|`. -/
theorem sharpRecentre_pointwise {v e : ℝ} (hv : 1 ≤ v) (he : 0 < e)
    (r Δ w U : EuclideanSpace ℝ ι) :
    eulerTiltStatistic (r + Δ - v • w) (v • U - v • w) ≤
      v ^ 2 * (1 + e) ^ 2 * ‖U‖ ^ 2 + v * |⟪r, U⟫| +
        v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * ‖w‖ ^ 2 + ‖Δ‖ ^ 2 / (2 * e) + v * |⟪r, w⟫| := by
  have hv0 : 0 < v := by linarith
  set a := U - w with ha
  set D := Δ - v • w with hD
  have h1 : v • U - v • w = v • a := by rw [ha, smul_sub]
  have h2 : r + Δ - v • w = r + D := by rw [hD]; abel
  have hnA : ‖v • a‖ ^ 2 = v ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hv0.le, mul_pow]
  have hin : ⟪r + D, v • a⟫ = v * (⟪r, a⟫ + ⟪D, a⟫) := by
    rw [real_inner_smul_right, inner_add_left]
  have hab : |⟪r + D, v • a⟫| ≤ v * |⟪r, U⟫| + v * |⟪r, w⟫| + v * (‖D‖ * ‖a‖) := by
    rw [hin, abs_mul, abs_of_pos hv0]
    have h3 : |⟪r, a⟫| ≤ |⟪r, U⟫| + |⟪r, w⟫| := by
      rw [ha, inner_sub_right]; exact abs_sub _ _
    have h4 : |⟪D, a⟫| ≤ ‖D‖ * ‖a‖ := abs_real_inner_le_norm _ _
    have h5 : |⟪r, a⟫ + ⟪D, a⟫| ≤ |⟪r, a⟫| + |⟪D, a⟫| := abs_add_le _ _
    nlinarith
  set X := ‖U‖ with hX
  set W := ‖w‖ with hW
  set A := ‖a‖ with hA
  set Dn := ‖D‖ with hDn
  set Δn := ‖Δ‖ with hΔn
  have hX0 : 0 ≤ X := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hDn0 : 0 ≤ Dn := norm_nonneg _
  have hΔ0 : 0 ≤ Δn := norm_nonneg _
  have hAle : A ≤ X + W := norm_sub_le _ _
  have hDle : Dn ≤ Δn + v * W := by
    calc Dn ≤ ‖Δ‖ + ‖v • w‖ := norm_sub_le _ _
      _ = Δn + v * W := by rw [norm_smul, Real.norm_of_nonneg hv0.le]
  have hA2 : A ^ 2 ≤ (1 + e) * X ^ 2 + (1 + 1 / e) * W ^ 2 := by
    have h : 2 * X * W ≤ e * X ^ 2 + W ^ 2 / e := by
      rw [← sub_nonneg]
      have : e * X ^ 2 + W ^ 2 / e - 2 * X * W = (e * X - W) ^ 2 / e := by field_simp; ring
      rw [this]; positivity
    have : A ^ 2 ≤ (X + W) ^ 2 := pow_le_pow_left₀ hA0 hAle 2
    have e1 : (1 + 1 / e) * W ^ 2 = W ^ 2 + W ^ 2 / e := by field_simp
    nlinarith
  have hD2 : Dn ^ 2 ≤ 2 * Δn ^ 2 + 2 * v ^ 2 * W ^ 2 := by
    have : Dn ^ 2 ≤ (Δn + v * W) ^ 2 := pow_le_pow_left₀ hDn0 hDle 2
    nlinarith [sq_nonneg (Δn - v * W)]
  have hyoung : v * (Dn * A) ≤ e * v ^ 2 * A ^ 2 + Dn ^ 2 / (4 * e) := by
    rw [← sub_nonneg]
    have : e * v ^ 2 * A ^ 2 + Dn ^ 2 / (4 * e) - v * (Dn * A) = (2 * e * v * A - Dn) ^ 2 / (4 * e) := by
      field_simp; ring
    rw [this]; positivity
  unfold eulerTiltStatistic
  rw [h1, h2, hnA]
  have hD4 : Dn ^ 2 / (4 * e) ≤ (2 * Δn ^ 2 + 2 * v ^ 2 * W ^ 2) / (4 * e) :=
    div_le_div_of_nonneg_right hD2 (by positivity)
  have hv2 : 0 ≤ v ^ 2 := by positivity
  have hq : v ^ 2 * (1 + e) * A ^ 2 ≤ v ^ 2 * (1 + e) * ((1 + e) * X ^ 2 + (1 + 1 / e) * W ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hfin : v ^ 2 * (1 + e) * ((1 + e) * X ^ 2 + (1 + 1 / e) * W ^ 2) +
      (2 * Δn ^ 2 + 2 * v ^ 2 * W ^ 2) / (4 * e) =
      v ^ 2 * (1 + e) ^ 2 * X ^ 2 + v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * W ^ 2 +
        Δn ^ 2 / (2 * e) := by
    field_simp; ring
  have hexp : v ^ 2 * A ^ 2 + (v * |⟪r, U⟫| + v * |⟪r, w⟫| + v * (Dn * A)) =
      v ^ 2 * (1 + e) * A ^ 2 - (e * v ^ 2 * A ^ 2 + Dn ^ 2 / (4 * e) - v * (Dn * A)) +
        Dn ^ 2 / (4 * e) + v * |⟪r, U⟫| + v * |⟪r, w⟫| - v ^ 2 * e * A ^ 2 + e * v ^ 2 * A ^ 2 := by
    ring
  nlinarith [hab, hyoung, hq, hD4, hfin]


/-- The constant terms of the sharp recentering, in plain real arithmetic. -/
theorem fp_const_bound {c₀ v e K W2 D2 R δ2 : ℝ} (hc₀ : 0 < c₀) (hv : 1 ≤ v) (he : 0 < e)
    (hW : W2 ≤ K / c₀) (hR : R ≤ K / c₀) (hD : D2 ≤ δ2) (hR0 : 0 ≤ R)
    (hD0 : 0 ≤ D2) :
    c₀ / (v ^ 2 * (1 + e) ^ 2) *
        (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * W2 + D2 / (2 * e) + v * R) ≤
      (fpMult e - 1) * K + c₀ * δ2 / (2 * e) := by
  have hv0 : 0 < v := by linarith
  set θ' := c₀ / (v ^ 2 * (1 + e) ^ 2) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have h1e : 1 ≤ (1 + e) ^ 2 := by nlinarith
  have hθc : θ' ≤ c₀ := by
    rw [hθ', div_le_iff₀ (by positivity)]
    have : 1 ≤ v ^ 2 * (1 + e) ^ 2 := by nlinarith
    nlinarith
  have t1 : θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * W2) ≤
      K * (1 / e + 1 / (2 * e * (1 + e) ^ 2)) := by
    have hcoef : θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e))) * (K / c₀) =
        K * (1 / e + 1 / (2 * e * (1 + e) ^ 2)) := by
      rw [hθ']; field_simp
    have hpos : 0 ≤ θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e))) := by positivity
    calc θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * W2)
        = θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e))) * W2 := by ring
      _ ≤ θ' * (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e))) * (K / c₀) :=
          mul_le_mul_of_nonneg_left hW hpos
      _ = _ := hcoef
  have t2 : θ' * (v * R) ≤ K / (1 + e) ^ 2 := by
    have h1 : θ' * v ≤ 1 / (1 + e) ^ 2 * c₀ := by
      rw [hθ']
      have : c₀ / (v ^ 2 * (1 + e) ^ 2) * v = c₀ / (v * (1 + e) ^ 2) := by field_simp
      rw [this, div_le_iff₀ (by positivity)]
      have : 1 / (1 + e) ^ 2 * c₀ * (v * (1 + e) ^ 2) = c₀ * v := by field_simp
      rw [this]
      exact le_mul_of_one_le_right hc₀.le hv
    calc θ' * (v * R) = (θ' * v) * R := by ring
      _ ≤ (1 / (1 + e) ^ 2 * c₀) * (K / c₀) :=
          mul_le_mul h1 hR hR0 (by positivity)
      _ = K / (1 + e) ^ 2 := by field_simp
  have t3 : θ' * (D2 / (2 * e)) ≤ c₀ * δ2 / (2 * e) := by
    calc θ' * (D2 / (2 * e)) = θ' * D2 / (2 * e) := by ring
      _ ≤ c₀ * δ2 / (2 * e) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hθc hD hD0 hc₀.le
  have e2 : (fpMult e - 1) * K = K * (1 / e + 1 / (2 * e * (1 + e) ^ 2)) + K / (1 + e) ^ 2 := by
    unfold fpMult; ring
  rw [e2, mul_add, mul_add]
  linarith

/-! ### Sharp recentering -/

set_option maxHeartbeats 1000000 in
/-- **Sharp real-time recentering of the exponential moment.**  An exponential moment of exponent `c₀` and
level `K` of the starting-point statistic `Θ_s` under `ν_{t,x}`, with displacement
`Δ = x - z - (e^{t-s}-1) m_s(z)` of norm at most `δ`, gives the own-centred exponential moment at `(t,x)` with
exponent `c₀ / (v² (1+e)²)`, `v = e^{t-s}`, and level `M(e) K + c₀ δ²/(2e)`, for every `e > 0`.
(`posteriorExpMoment_of_common_centre` has the exponent `c₀/12` and the level `3K + δ²`.) -/
theorem posteriorExpMoment_of_common_centre_sharp (s t : ℝ) (z x : EuclideanSpace ℝ ι)
    {c₀ K δ e : ℝ} (hc₀ : 0 < c₀) (he : 0 < e)
    (hst : s ≤ t)
    (hδ : ‖channelPosteriorPairDisplacement prior s t z x‖ ≤ δ)
    (hexp : Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior t x))
    (hmom : (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t x) ≤ Real.exp K) :
    PosteriorExpMoment prior t x (fpExp c₀ (Real.exp (t - s)) e)
      (fpMult e * K + c₀ * δ ^ 2 / (2 * e)) := by
  set ν := Channel.posterior prior t x with hν
  set Θs := channelExpMomentStatistic prior s z with hΘs
  set v := Real.exp (t - s) with hvdef
  set U := Channel.posteriorFluctuation prior s z with hU
  set r := z - Channel.posteriorMean prior s z with hr
  set Δ := channelPosteriorPairDisplacement prior s t z x with hΔ
  have hv1 : 1 ≤ v := Real.one_le_exp (by linarith)
  have hv0 : 0 < v := by linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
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
  have hmean : (∫ y, U y ∂ν) = testedMeanOffset prior s z t x := by
    have hsi : Integrable (fun y : EuclideanSpace ℝ ι => Real.exp s • y) ν :=
      (memLp_signal_posterior prior s t x).integrable (by norm_num)
    have h1 : (∫ y, U y ∂ν) = (∫ y, Real.exp s • y ∂ν) - Channel.posteriorMean prior s z := by
      simp only [hU, Channel.posteriorFluctuation]
      rw [integral_sub hsi (integrable_const _)]
      simp
    rw [h1, hν, integral_signal_posterior]
    rfl
  set w := testedMeanOffset prior s z t x with hw
  have hζv : Channel.posteriorMean prior t x - v • Channel.posteriorMean prior s z = v • w := by
    simp only [hw, testedMeanOffset, hvdef]
    rw [smul_sub, smul_smul, ← Real.exp_add]
    have : t - s + (s - t) = 0 := by ring
    rw [this]
    simp
  have hw2 : ‖w‖ ^ 2 ≤ K / c₀ := by
    rw [← hmean]
    exact (norm_sq_integral_le_integral_norm_sq_vec hUi hU2i).trans
      ((integral_mono hU2i hΘi hnormsq).trans hΘm)
  have hwr : |⟪r, w⟫| ≤ K / c₀ := by
    rw [← hmean, ← integral_inner hUi]
    exact (abs_integral_le_integral_abs).trans ((integral_mono hIi hΘi hinner).trans hΘm)
  have hΔn : ‖Δ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  -- pointwise
  set θ' := fpExp c₀ v e with hθ'
  have hθ'0 : 0 < θ' := fpExp_pos hc₀ hv1 he
  set Cc := v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * ‖w‖ ^ 2 + ‖Δ‖ ^ 2 / (2 * e) + v * |⟪r, w⟫| with hCc
  have hθM : θ' * (v ^ 2 * (1 + e) ^ 2) = c₀ := by
    rw [hθ']; unfold fpExp; field_simp
  have hθv : θ' * v ≤ c₀ := by
    have : θ' * v ≤ θ' * (v ^ 2 * (1 + e) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hθ'0.le
      have h1 : 1 ≤ (1 + e) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hpt : ∀ y, θ' * channelExpMomentStatistic prior t x y ≤ θ' * Cc + c₀ * Θs y := by
    intro y
    have h := sharpRecentre_pointwise (v := v) (e := e) hv1 he r Δ w (U y)
    have hrec := channelExpMomentStatistic_recentered prior s t z x y
    rw [hζv] at hrec
    have hΘ' : channelExpMomentStatistic prior t x y ≤
        v ^ 2 * (1 + e) ^ 2 * ‖U y‖ ^ 2 + v * |⟪r, U y⟫| + Cc := by
      rw [hrec]
      have := h
      rw [hCc]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hΘ' hθ'0.le
    have e1 : θ' * (v ^ 2 * (1 + e) ^ 2 * ‖U y‖ ^ 2 + v * |⟪r, U y⟫| + Cc) =
        c₀ * ‖U y‖ ^ 2 + θ' * v * |⟪r, U y⟫| + θ' * Cc := by
      rw [← hθM]; ring
    have e2 : θ' * v * |⟪r, U y⟫| ≤ c₀ * |⟪r, U y⟫| :=
      mul_le_mul_of_nonneg_right hθv (abs_nonneg _)
    have hΘy : Θs y = ‖U y‖ ^ 2 + |⟪r, U y⟫| := rfl
    rw [hΘy]
    nlinarith
  have hmeasT : Measurable (fun y => Real.exp (θ' * channelExpMomentStatistic prior t x y)) :=
    ((measurable_channelExpMomentStatistic t x).const_mul θ').exp
  have hdom : ∀ y, Real.exp (θ' * channelExpMomentStatistic prior t x y) ≤
      Real.exp (θ' * Cc) * Real.exp (c₀ * Θs y) := fun y => by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hpt y)
  have hint : Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior t x y)) ν :=
    (hexp.const_mul (Real.exp (θ' * Cc))).mono' hmeasT.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hdom y)
  refine ⟨hint, ?_⟩
  have hbound : (∫ y, Real.exp (θ' * channelExpMomentStatistic prior t x y) ∂ν) ≤
      Real.exp (θ' * Cc) * Real.exp K := by
    calc _ ≤ ∫ y, Real.exp (θ' * Cc) * Real.exp (c₀ * Θs y) ∂ν :=
          integral_mono hint (hexp.const_mul _) hdom
      _ = Real.exp (θ' * Cc) * ∫ y, Real.exp (c₀ * Θs y) ∂ν := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)
  refine hbound.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkey := fp_const_bound (c₀ := c₀) (v := v) (e := e) (K := K) (W2 := ‖w‖ ^ 2)
    (D2 := ‖Δ‖ ^ 2) (R := |⟪r, w⟫|) (δ2 := δ ^ 2) hc₀ hv1 he hw2 hwr hΔn
    (abs_nonneg _) (sq_nonneg _)
  have e1 : θ' * Cc = c₀ / (v ^ 2 * (1 + e) ^ 2) *
      (v ^ 2 * ((1 + e) ^ 2 / e + 1 / (2 * e)) * ‖w‖ ^ 2 + ‖Δ‖ ^ 2 / (2 * e) + v * |⟪r, w⟫|) := by
    rw [hCc, hθ']; rfl
  rw [e1]
  nlinarith [hkey]


/-! ### Monotonicity -/

section Mono
variable {prior}

/-- The exponent of the exponential moment bound may be decreased (`Θ ≥ 0`). -/
theorem PosteriorExpMoment.mono_exponent {u : ℝ} {x : EuclideanSpace ℝ ι} {θ θ' D : ℝ}
    (h : PosteriorExpMoment prior u x θ D) (hθ : θ' ≤ θ) :
    PosteriorExpMoment prior u x θ' D := by
  have hle : ∀ y, Real.exp (θ' * channelExpMomentStatistic prior u x y) ≤
      Real.exp (θ * channelExpMomentStatistic prior u x y) := fun y =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ (channelExpMomentStatistic_nonneg u x y))
  have hi : Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior u x y))
      (Channel.posterior prior u x) :=
    h.1.mono' (((measurable_channelExpMomentStatistic u x).const_mul θ').exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hle y)
  exact ⟨hi, (integral_mono hi h.1 hle).trans h.2⟩

end Mono

theorem fpStartLevel_mono {κ c₀ v V K₀ Δsq : ℝ} (hκ : 0 < κ) (hc : c₀ < κ) (hK : 0 ≤ K₀)
    (hΔ : 0 ≤ Δsq) (hv : 1 ≤ v) (hvV : v ≤ V) :
    fpStartLevel κ c₀ v K₀ Δsq ≤ fpStartLevel κ c₀ V K₀ Δsq := by
  unfold fpStartLevel
  have hg : 0 < κ - c₀ := by linarith
  have h1 : v ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) hvV 2
  have h2 : K₀ * (v ^ 2 - 1) / (2 * κ) ≤ K₀ * (V ^ 2 - 1) / (2 * κ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have h3 : v ^ 2 * Δsq / (4 * (κ - c₀)) ≤ V ^ 2 * Δsq / (4 * (κ - c₀)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hΔ) (by positivity)
  have e1 : K₀ * (1 + (v ^ 2 - 1) / (2 * κ)) = K₀ + K₀ * (v ^ 2 - 1) / (2 * κ) := by ring
  have e2 : K₀ * (1 + (V ^ 2 - 1) / (2 * κ)) = K₀ + K₀ * (V ^ 2 - 1) / (2 * κ) := by ring
  rw [e1, e2]
  linarith

theorem fpStartLevel_mono_data {κ c₀ v K₀ K₀' Δsq Δsq' : ℝ} (hκ : 0 < κ) (hc : c₀ < κ)
    (hK : K₀ ≤ K₀') (hΔ : Δsq ≤ Δsq') (hv : 1 ≤ v) :
    fpStartLevel κ c₀ v K₀ Δsq ≤ fpStartLevel κ c₀ v K₀' Δsq' := by
  unfold fpStartLevel
  have hg : 0 < κ - c₀ := by linarith
  have h0 : 0 ≤ 1 + (v ^ 2 - 1) / (2 * κ) := by
    have : 0 ≤ v ^ 2 - 1 := by nlinarith
    positivity
  have h1 : K₀ * (1 + (v ^ 2 - 1) / (2 * κ)) ≤ K₀' * (1 + (v ^ 2 - 1) / (2 * κ)) :=
    mul_le_mul_of_nonneg_right hK h0
  have h3 : v ^ 2 * Δsq / (4 * (κ - c₀)) ≤ v ^ 2 * Δsq' / (4 * (κ - c₀)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ (by positivity)) (by positivity)
  linarith

theorem fpLevel_mono {κ c₀ v V K₀ Δsq e : ℝ} (hκ : 0 < κ) (hc : c₀ < κ) (hK : 0 ≤ K₀)
    (hΔ : 0 ≤ Δsq) (he : 0 < e) (hv : 1 ≤ v) (hvV : v ≤ V) :
    fpLevel κ c₀ v e K₀ Δsq ≤ fpLevel κ c₀ V e K₀ Δsq := by
  unfold fpLevel
  have := mul_le_mul_of_nonneg_left (fpStartLevel_mono hκ hc hK hΔ hv hvV) (fpMult_nonneg he)
  linarith

theorem fpLevel_mono_data {κ c₀ v K₀ K₀' Δsq Δsq' e : ℝ} (hκ : 0 < κ) (hc : c₀ < κ)
    (hc₀ : 0 < c₀) (he : 0 < e) (hK : K₀ ≤ K₀') (hΔ : Δsq ≤ Δsq') (hv : 1 ≤ v) :
    fpLevel κ c₀ v e K₀ Δsq ≤ fpLevel κ c₀ v e K₀' Δsq' := by
  unfold fpLevel
  have h1 := mul_le_mul_of_nonneg_left (fpStartLevel_mono_data hκ hc hK hΔ hv) (fpMult_nonneg he)
  have h2 : c₀ * Δsq / (2 * e) ≤ c₀ * Δsq' / (2 * e) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hc₀.le) (by positivity)
  linarith

theorem fpExp_anti {c₀ v V e : ℝ} (hc₀ : 0 < c₀) (he : 0 < e) (hv : 1 ≤ v) (hvV : v ≤ V) :
    fpExp c₀ V e ≤ fpExp c₀ v e := by
  unfold fpExp
  have h1 : v ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) hvV 2
  apply div_le_div_of_nonneg_left hc₀.le (by positivity)
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ### The lemma -/

/-- **Exponent-preserving forward posterior moments** (sharp form of `forwardPosteriorMoments`).

Let `PosteriorExpMoment prior s z κ K₀`, `0 < c₀ < κ`, `e > 0`, `τ ≥ 0`, `v = e^τ` with `v - 1 ≤ κ - c₀`.
For every real `Δ` and `x = z + (e^τ - 1) m_s(z) + Δ` (`channelEulerPoint`), with
`K₁ = fpStartLevel κ c₀ v K₀ |Δ|²`:

1. `|m_{s+τ}(x) - e^τ m_s(z)| ≤ v √(K₁/c₀)`;
2. `PosteriorExpMoment prior (s+τ) x (c₀/(v²(1+e)²)) (fpLevel κ c₀ v e K₀ |Δ|²)`: the own-centred exponential
   moment at the later point with exponent `c₀/(v²(1+e)²)` (close to `κ/(1+e)²` for `v ≈ 1`,
   `c₀ ≈ κ`) and level `M(e) K₁ + c₀|Δ|²/(2e)`;
3. `E_{ν_{s+τ,x}} exp{c₀ (|U|² + |r·U|)} ≤ exp K₁` (starting-point statistic, with integrability).

No smallness of `τ K₀` or `Δ` is assumed. -/
theorem forwardPreservingMoments (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) {κ c₀ e K₀ : ℝ} (hκ : 0 < κ)
    (hc₀ : 0 < c₀) (hcκ : c₀ < κ) (he : 0 < e) (hm : PosteriorExpMoment prior s z κ K₀)
    (hτ0 : 0 ≤ τ) (hv : Real.exp τ - 1 ≤ κ - c₀) :
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z‖ ≤
      Real.exp τ * Real.sqrt (fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2) / c₀) ∧
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ)
      (fpExp c₀ (Real.exp τ) e) (fpLevel κ c₀ (Real.exp τ) e K₀ (‖Δ‖ ^ 2)) ∧
    Integrable (fun y => Real.exp (c₀ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ∧
    (∫ y, Real.exp (c₀ * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior (s + τ) (channelEulerPoint prior s τ z Δ)) ≤
      Real.exp (fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2)) := by
  obtain ⟨hI, hB⟩ := forward_startStatistic_moment_sharp prior s τ z Δ hκ hm hτ0 hcκ hv
  have hdisp : channelPosteriorPairDisplacement prior s (s + τ) z (channelEulerPoint prior s τ z Δ) = Δ := by
    unfold channelPosteriorPairDisplacement channelEulerPoint
    rw [add_sub_cancel_left]
    abel
  refine ⟨?_, ?_, hI, hB⟩
  · have hζ := forward_meanOffset_sq_le prior s (s + τ) z (channelEulerPoint prior s τ z Δ) hc₀ hI hB
    set ζt := testedMeanOffset prior s z (s + τ) (channelEulerPoint prior s τ z Δ) with hζt
    have hzeq : Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z = Real.exp τ • ζt := by
      simp only [hζt, testedMeanOffset]
      rw [smul_sub, smul_smul, ← Real.exp_add]
      have : τ + (s - (s + τ)) = 0 := by ring
      rw [this]
      simp
    rw [hzeq, norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos τ).le
    have := Real.abs_le_sqrt hζ
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  · have := posteriorExpMoment_of_common_centre_sharp prior s (s + τ) z
      (channelEulerPoint prior s τ z Δ) (K := fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2))
      (δ := ‖Δ‖) (e := e) hc₀ he (by linarith) (by rw [hdisp]) hI hB
    rw [show s + τ - s = τ by ring] at this
    unfold fpLevel
    exact this


/-! ### The corollary used by `lem:propagation` -/

/-- **Moments at a nominal point before its test, exponent-preserving form** (analogue of
`forwardMoments_nominal`).  Start from `PosteriorExpMoment prior s z κ K₀` with `K₀ ≤ A d₁`, let
`x = z + (e^τ - 1) m_s(z) + Δ` with `0 ≤ τ ≤ 3h`, `e^{3h} - 1 ≤ κ - c₀` and `|Δ|² ≤ Dd`, and put
`V = e^{3h}`.  Then the own-centred exponential moment holds at `(s+τ, x)` with exponent
`c₀/(V²(1+e)²)` and level `fpLevel κ c₀ V e (A d₁) Dd`; and for every cached estimate `m̂` with
`|m̂ - m_s(z)| ≤ E`, `|m_{s+τ}(x) - e^τ m̂| ≤ V √(K₁/c₀) + V E` with
`K₁ = fpStartLevel κ c₀ V (A d₁) Dd`. -/
theorem forwardPreserving_nominal (s τ h : ℝ) (z Δ mhat : EuclideanSpace ℝ ι)
    {κ c₀ e K₀ A d₁ E Dd : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀) (hcκ : c₀ < κ) (he : 0 < e)
    (hK₀ : 0 ≤ K₀) (hKA : K₀ ≤ A * d₁) (hm : PosteriorExpMoment prior s z κ K₀)
    (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h) (h3 : Real.exp (3 * h) - 1 ≤ κ - c₀)
    (hΔ : ‖Δ‖ ^ 2 ≤ Dd) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ)
      (fpExp c₀ (Real.exp (3 * h)) e) (fpLevel κ c₀ (Real.exp (3 * h)) e (A * d₁) Dd) ∧
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) - Real.exp τ • mhat‖ ≤
      Real.exp (3 * h) * Real.sqrt
        (fpStartLevel κ c₀ (Real.exp (3 * h)) (A * d₁) Dd / c₀) + Real.exp (3 * h) * E := by
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  have hvV : Real.exp τ ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr hτh
  have hvκ : Real.exp τ - 1 ≤ κ - c₀ := by linarith
  have hΔ0 : 0 ≤ Dd := (sq_nonneg _).trans hΔ
  obtain ⟨h1, h2, -, -⟩ := forwardPreservingMoments prior s τ z Δ hκ hc₀ hcκ he hm hτ0 hvκ
  have hKle : fpStartLevel κ c₀ (Real.exp τ) K₀ (‖Δ‖ ^ 2) ≤
      fpStartLevel κ c₀ (Real.exp (3 * h)) (A * d₁) Dd :=
    (fpStartLevel_mono hκ hcκ hK₀ (sq_nonneg _) hv1 hvV).trans
      (fpStartLevel_mono_data hκ hcκ hKA hΔ (hv1.trans hvV))
  refine ⟨?_, ?_⟩
  · refine (h2.mono_budget ?_).mono_exponent (fpExp_anti hc₀ he hv1 hvV)
    exact (fpLevel_mono hκ hcκ hK₀ (sq_nonneg _) he hv1 hvV).trans
      (fpLevel_mono_data hκ hcκ hc₀ he hKA hΔ (hv1.trans hvV))
  · have hsplit : Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • mhat =
        (Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
          Real.exp τ • Channel.posteriorMean prior s z) +
        Real.exp τ • (Channel.posteriorMean prior s z - mhat) := by
      module
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine h1.trans (mul_le_mul hvV (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        (Real.exp_pos _).le)
      exact div_le_div_of_nonneg_right hKle hc₀.le
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le, norm_sub_rev]
      exact mul_le_mul hvV hcache (norm_nonneg _) (Real.exp_pos _).le


/-! ### Numerical instance at the sampler's start exponent `κ = 1/32` -/

theorem fpLevel_thirtyTwo_le {K Dd : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ Dd) :
    fpLevel (1 / 32) (63 / 2048) (1 + 1 / 2048) 1 K Dd ≤ 5 / 2 * K + 1218 * Dd := by
  unfold fpLevel fpStartLevel fpMult
  norm_num
  nlinarith

theorem fpExp_thirtyTwo_ge : (1 : ℝ) / 131 ≤ fpExp (63 / 2048) (1 + 1 / 2048) 1 := by
  unfold fpExp
  norm_num

/-- Constants at `κ = 1/32`, `c₀ = 63κ/64 = 63/2048`, `e = 1`, `e^{3h} ≤ 1 + 1/2048`:
exponent `1/131` and level `(5/2) A d₁ + 1218 |Δ|²` (`K₀ ≤ A d₁`, `|Δ|² ≤ Dd`). -/
theorem forwardPreserving_thirtyTwo (s τ h : ℝ) (z Δ : EuclideanSpace ℝ ι) {K₀ A d₁ Dd : ℝ}
    (hK₀ : 0 ≤ K₀) (hKA : K₀ ≤ A * d₁) (hm : PosteriorExpMoment prior s z (1 / 32) K₀)
    (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h) (h3 : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hΔ : ‖Δ‖ ^ 2 ≤ Dd) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (1 / 131)
      (5 / 2 * (A * d₁) + 1218 * Dd) := by
  have hΔ0 : 0 ≤ Dd := (sq_nonneg _).trans hΔ
  have hAd : 0 ≤ A * d₁ := hK₀.trans hKA
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ0
  have hvV : Real.exp τ ≤ 1 + 1 / 2048 :=
    (Real.exp_le_exp.mpr hτh).trans h3
  obtain ⟨-, h2, -, -⟩ := forwardPreservingMoments prior s τ z Δ (κ := 1 / 32) (c₀ := 63 / 2048)
    (e := 1) (K₀ := K₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hτ0
    (by norm_num at hvV ⊢; linarith)
  refine (h2.mono_budget ?_).mono_exponent
    ((fpExp_thirtyTwo_ge).trans (fpExp_anti (by norm_num) (by norm_num) hv1 hvV))
  exact ((fpLevel_mono (by norm_num) (by norm_num) hK₀ (sq_nonneg _) (by norm_num) hv1 hvV).trans
    (fpLevel_mono_data (by norm_num) (by norm_num) (by norm_num) (by norm_num) hKA hΔ
      (by linarith))).trans (fpLevel_thirtyTwo_le hAd hΔ0)

end SqrtDiffusion.Posterior
