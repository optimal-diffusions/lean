import SqrtDiffusion.Posterior.ChannelShiftKL
import SqrtDiffusion.Posterior.ChannelComplexTiltRecentering

/-! # Explicit radius/tail packaging for actual spatial posterior shift control -/
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

theorem norm_segment_displacement_le (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (Δ : EuclideanSpace ℝ ι) : ‖θ • Δ‖ ≤ ‖Δ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)).trans_eq (one_mul _)

/-- The hierarchy radius controls the independent local recentering radius. -/
theorem displacement_le_recenter_radius (c K R : ℝ) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hKR : K ≤ R ^ 2) (Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ eulerTiltCommonRadius c) :
    ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hsR : Real.sqrt K ≤ R := (Real.sqrt_le_left hR).2 hKR
  apply (le_div_iff₀ hs).2
  exact (mul_le_mul_of_nonneg_left hsR (norm_nonneg _)).trans hΔ

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The source's full exponential statistic supplies the radial input to the segment bound. -/
theorem channel_shift_radial_exponential_control (u c K : ℝ) (hc : 0 < c)
    (x : EuclideanSpace ℝ ι)
    (hexp : Integrable (fun y => Real.exp (c * channelComplexTiltStatistic prior u x y))
      (Channel.posterior prior u x))
    (hmoment : ∫ y, Real.exp (c * channelComplexTiltStatistic prior u x y)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x) ≤ Real.exp K := by
  have hp (y : EuclideanSpace ℝ ι) : Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2) ≤
      Real.exp (c * channelComplexTiltStatistic prior u x y) := by
    apply Real.exp_monotone
    apply mul_le_mul_of_nonneg_left _ hc.le
    unfold channelComplexTiltStatistic eulerTiltStatistic
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hi : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) := by
    refine hexp.mono' (by unfold Channel.posteriorFluctuation; fun_prop) ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hp y
  exact ⟨hi, (integral_mono hi hexp hp).trans hmoment⟩

/-- Recentered source exponential moments hold at every actual point of the segment. -/
theorem channel_shift_recentered_exponential_control (u θ c K R : ℝ)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ eulerTiltCommonRadius c)
    (hexp : Integrable (fun y => Real.exp (c * channelComplexTiltStatistic prior u x y))
      (Channel.posterior prior u x))
    (hmoment : ∫ y, Real.exp (c * channelComplexTiltStatistic prior u x y)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    Integrable (fun y => Real.exp ((c / 6) * channelComplexTiltStatistic prior u (x + θ • Δ) y))
      (Channel.posterior prior u (x + θ • Δ)) ∧
    (∫ y, Real.exp ((c / 6) * channelComplexTiltStatistic prior u (x + θ • Δ) y)
      ∂Channel.posterior prior u (x + θ • Δ)) ≤ Real.exp ((17 + c) * K) := by
  have hlocal := (norm_segment_displacement_le θ hθ Δ).trans
    (displacement_le_recenter_radius c K R hK hR hKR Δ hΔ)
  exact channelComplexTilt_recentered_exponential_bound prior u x (θ • Δ) hK hc hlocal hexp hmoment

/-- Concrete shift control under explicit hierarchy/radius/tail conditions, without an informal smallness premise. -/
theorem channel_spatial_shift_control (u c K R L : ℝ) (hc : 0 < c)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2) (hL : 1 ≤ L)
    (x Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hΔquad : ‖Δ‖ ^ 2 / c ≤ 1) (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hexp : Integrable (fun y => Real.exp (c * channelComplexTiltStatistic prior u x y))
      (Channel.posterior prior u x))
    (hmoment : ∫ y, Real.exp (c * channelComplexTiltStatistic prior u x y)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun y => Real.exp ((c / 6) * channelComplexTiltStatistic prior u (x + θ • Δ) y))
        (Channel.posterior prior u (x + θ • Δ)) ∧
      (∫ y, Real.exp ((c / 6) * channelComplexTiltStatistic prior u (x + θ • Δ) y)
        ∂Channel.posterior prior u (x + θ • Δ)) ≤ Real.exp ((17 + c) * K) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x + θ • Δ))) ≤ 3 * L) ∧
    (∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖Channel.posteriorMean prior u (x + θ₂ • Δ) - Channel.posteriorMean prior u (x + θ₁ • Δ)‖ ≤
        3 * L * |θ₂ - θ₁| * ‖Δ‖) ∧
    (∀ s z, (klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal +
        ⟪Δ, Channel.posteriorMean prior u x - Real.exp (u - s) • Channel.posteriorMean prior s z⟫ +
        3 * L * ‖Δ‖ ^ 2) := by
  have hbounded : ‖Δ‖ * R ≤ Real.log 2 := hΔ.trans (min_le_left _ _)
  have hlocal : ‖Δ‖ * R ≤ eulerTiltCommonRadius c := hΔ.trans (min_le_right _ _)
  have htail := segmentTilt_tail_le_one_of_parameters c K R hc Δ hΔquad hradius
  obtain ⟨hiradial, hradial⟩ := channel_shift_radial_exponential_control prior u c K hc x hexp hmoment
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    have hm := channel_shift_recentered_exponential_control prior u θ c K R hc hK hR hKR hθ x Δ hlocal hexp hmoment
    exact ⟨hm.1, hm.2, posterior_spatial_covariance_le_three prior u θ c K R L hc hθ hR hL
      x Δ hbounded htail hiradial hradial hcov⟩
  · intro θ₁ hθ₁ θ₂ hθ₂
    exact posterior_spatial_mean_sub_le prior u θ₁ θ₂ c K R L hc hθ₁ hθ₂ hR hL x Δ hbounded htail
      hiradial hradial hcov
  · intro s z
    exact toReal_klDiv_posterior_spatial_shift_le prior s u c K R L hc hR hL z x Δ hbounded htail
      hiradial hradial hcov

end SqrtDiffusion.Posterior
