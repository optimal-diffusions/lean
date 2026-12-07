import SqrtDiffusion.Posterior.FineLocalNeighborhood
import SqrtDiffusion.Predictor.BernsteinEllipse

/-!
# The ellipse `E_ρ([s,s+h])` inside the local time neighbourhood of a starting point

For a fine interval `[s,s+h]` the manuscript (proof of `lem:single-panel-fine`) places the whole filled
Bernstein ellipse `E_ρ([s,s+h])` in the complex time neighbourhood `|τ| ≤ c₁/d₁` of `lem:local-posterior`,
including its small extension before `s`, once `h d₁` is small.  This file proves that geometric fact with
explicit constants (`ρ ≥ 1` arbitrary; `ρ = 1.04` and `ρ ≤ 21/20` are corollaries) and combines it with
the continuation bounds of `FineLocalNeighborhood`.

The time offset of a point `u ∈ E_ρ([s,s+h])` is `τ = u - s`; the neighbourhood is entered at the
parameter `(τ, Δ)`, `Δ` complex with `|Δ| ≤ c₁/√d₁`.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

open SqrtDiffusion.Predictor

/-- The factor `1 + (ρ-1)²/4`: every point of `E_ρ([a,b])` is within `(1 + (ρ-1)²/4)(b-a)` of the focus `a`. -/
def fineEllipseConstant (ρ : ℝ) : ℝ := 1 + (ρ - 1) ^ 2 / 4

theorem fineEllipseConstant_pos (ρ : ℝ) : 0 < fineEllipseConstant ρ := by
  unfold fineEllipseConstant
  positivity

theorem one_le_fineEllipseConstant (ρ : ℝ) : 1 ≤ fineEllipseConstant ρ := by
  unfold fineEllipseConstant
  nlinarith [sq_nonneg (ρ - 1)]

/-- For `1 ≤ ρ ≤ 21/20` (covers `ρ_* = 1.04` and `ρ_J = 1 + c_ρ/J`) the factor is below `2`. -/
theorem fineEllipseConstant_le_two {ρ : ℝ} (hρ : ρ ≤ 21 / 20) (hρ1 : 1 ≤ ρ) :
    fineEllipseConstant ρ ≤ 2 := by
  unfold fineEllipseConstant
  nlinarith

private theorem add_inv_le_two_add_sq {ρ : ℝ} (hρ : 1 ≤ ρ) : ρ + ρ⁻¹ ≤ 2 + (ρ - 1) ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have h : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
  have h2 : (ρ - 1) ^ 2 / ρ ≤ (ρ - 1) ^ 2 := by
    rw [div_le_iff₀ hρ0]
    nlinarith [sq_nonneg (ρ - 1)]
  linarith

/-- Every point of `E_ρ([a,b])` lies within `(1 + (ρ-1)²/4)(b-a)` of the endpoint `a`. -/
theorem panelEllipse_norm_sub_left_le {a b ρ : ℝ} (hab : a < b) (hρ : 1 ≤ ρ) {u : ℂ}
    (hu : u ∈ panelEllipse a b ρ) : ‖u - a‖ ≤ fineEllipseConstant ρ * (b - a) := by
  rw [mem_panelEllipse_iff_foci hab hρ] at hu
  have hd : 0 < b - a := sub_pos.mpr hab
  have htri : ‖u - a‖ ≤ ‖u - b‖ + (b - a) := by
    have h := norm_sub_le_norm_sub_add_norm_sub u (b : ℂ) (a : ℂ)
    have hba : ‖(b : ℂ) - a‖ = b - a := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hd.le]
    linarith
  have hq := add_inv_le_two_add_sq hρ
  have hb : (b - a) * (ρ + ρ⁻¹) / 2 ≤ (b - a) * (2 + (ρ - 1) ^ 2) / 2 := by
    gcongr
  unfold fineEllipseConstant
  nlinarith

/-- The small extension of the ellipse before `a`: `Re(u - a) ≥ -((ρ-1)²/4)(b-a)`. -/
theorem panelEllipse_re_sub_left_ge {a b ρ : ℝ} (hab : a < b) (hρ : 1 ≤ ρ) {u : ℂ}
    (hu : u ∈ panelEllipse a b ρ) : -((ρ - 1) ^ 2 / 4 * (b - a)) ≤ (u - a).re := by
  rw [mem_panelEllipse_iff_foci hab hρ] at hu
  have hd : 0 < b - a := sub_pos.mpr hab
  by_cases hx : 0 ≤ (u - a).re
  · have : 0 ≤ (ρ - 1) ^ 2 / 4 * (b - a) := by positivity
    linarith
  · have hx := not_le.mp hx
    have h1 : -(u - a).re ≤ ‖u - a‖ := by
      have := Complex.abs_re_le_norm (u - a)
      linarith [neg_le_abs (u - a).re]
    have h2 : -(u - a).re + (b - a) ≤ ‖u - b‖ := by
      have hre : (u - b).re = (u - a).re - (b - a) := by simp
      have := Complex.abs_re_le_norm (u - b)
      have h3 := neg_abs_le (u - b).re
      rw [hre] at this h3
      linarith [neg_le_abs ((u - a).re - (b - a))]
    have hq := add_inv_le_two_add_sq hρ
    have hb : (b - a) * (ρ + ρ⁻¹) / 2 ≤ (b - a) * (2 + (ρ - 1) ^ 2) / 2 := by
      gcongr
    nlinarith

/-- The ellipse `E_ρ([s,s+h])` lies in the time ball `|τ| ≤ c₁/d₁` around `s` once
`(1 + (ρ-1)²/4) h d₁ ≤ c₁`; here `τ = u - s`. -/
theorem panelEllipse_time_mem {s h ρ c₁ d₁ : ℝ} (hh : 0 < h) (hρ : 1 ≤ ρ) (hd₁ : 0 < d₁)
    (hmargin : fineEllipseConstant ρ * h * d₁ ≤ c₁) {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖u - s‖ ≤ c₁ / d₁ := by
  have hb := panelEllipse_norm_sub_left_le (by linarith : s < s + h) hρ hu
  rw [show s + h - s = h by ring] at hb
  rw [le_div_iff₀ hd₁]
  nlinarith

/-- The explicit margin for `ρ ≤ 21/20`: `h d₁ ≤ c₁/2` suffices. -/
theorem fineEllipse_margin_of_half {h ρ c₁ d₁ : ℝ} (hh : 0 < h) (hρ : ρ ≤ 21 / 20) (hρ1 : 1 ≤ ρ)
    (hd₁ : 0 < d₁) (hhd : h * d₁ ≤ c₁ / 2) :
    fineEllipseConstant ρ * h * d₁ ≤ c₁ := by
  have h2 := fineEllipseConstant_le_two hρ hρ1
  have hpos : 0 ≤ h * d₁ := by positivity
  calc fineEllipseConstant ρ * h * d₁ = fineEllipseConstant ρ * (h * d₁) := by ring
    _ ≤ 2 * (h * d₁) := by gcongr
    _ ≤ c₁ := by linarith

/-- The fine-scale margin `h d₁ ≤ L⁻⁵` (manuscript `h_f d₁ = 𝔏₂⁻⁵`) implies `h d₁ ≤ c₁/2` as soon as
`2 ≤ c₁ L⁵`, i.e. once the margin parameter `L ≥ 1` is large enough (a numerical hypothesis, not an
assumption on the posterior). -/
theorem fineEllipse_half_of_inv_pow {h d₁ c₁ L : ℝ} (hL : 0 < L) (hc₁ : 2 ≤ c₁ * L ^ 5)
    (hhd : h * d₁ ≤ 1 / L ^ 5) : h * d₁ ≤ c₁ / 2 := by
  have hL5 : 0 < L ^ 5 := by positivity
  have h1 : 1 / L ^ 5 ≤ c₁ / 2 := by
    rw [div_le_div_iff₀ hL5 (by norm_num)]
    linarith
  exact hhd.trans h1

/-- For `u ∈ E_ρ([s,s+h])` and `‖Δ‖ ≤ c₁/√d₁` the parameter `(u - s, Δ)` lies in the local neighbourhood. -/
theorem fineLocalDomain_ellipse_mem {s h ρ c₁ d₁ : ℝ} (hh : 0 < h) (hρ : 1 ≤ ρ) (hd₁ : 0 < d₁)
    (hmargin : fineEllipseConstant ρ * h * d₁ ≤ c₁) {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ)
    {ι : Type*} [Fintype ι] {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖ ≤ c₁ / Real.sqrt d₁) :
    ((u - s, Δ) : EulerTiltParameter ι) ∈ fineLocalDomain (ι := ι) c₁ d₁ :=
  ⟨panelEllipse_time_mem hh hρ hd₁ hmargin hu, hΔ⟩

/-- Real points of the interval correspond to real parameters: for `u ∈ [s,s+h]` and real `Δ`, the
parameter of `(u:ℂ)` is `channelComplexRealParameter (u - s) Δ`, so the continuation is the actual
posterior at the Euler point `z + (e^{u-s} - 1) m_s + Δ`. -/
theorem fineLocal_ellipse_real_parameter {ι : Type*} [Fintype ι] (s u : ℝ) (Δ : EuclideanSpace ℝ ι) :
    (((u : ℂ) - s, realEuclideanComplexification Δ) : EulerTiltParameter ι) =
      channelComplexRealParameter (u - s) Δ := by
  simp [channelComplexRealParameter]

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- `lem:local-posterior`(a),(b) over the whole ellipse `E_ρ([s,s+h])` (in the time variable
`u ↔ τ = u - s`), for complex displacements `Δ` in the spatial ball.  The margin
`(1 + (ρ-1)²/4) h d₁ ≤ c₁` is an explicit numerical hypothesis.

Conclusions at `p = (u - s, Δ)`: `p` is in the open working domain; the partition is non-zero and the
continued density is a normalized `L¹` density; the mean offset obeys
`|m_u(x) - v m_s| ≤ A (1 + (ρ-1)²/4) h d₁^{3/2} + B |Δ| d₁` and the Frobenius norm of the covariance
is at most `D d₁`. -/
theorem fineLocal_ellipse_bounds (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ h ρ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hh : 0 < h) (hρ : 1 ≤ ρ)
    (hm : LocalMoments prior s z c C d₁)
    (hmargin : fineEllipseConstant ρ * h * d₁ ≤ fineLocalRadius c C)
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) {Δ : EuclideanSpace ℂ ι}
    (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁) :
    ((u - s, Δ) : EulerTiltParameter ι) ∈ eulerTiltWorkingDomain (C * d₁) c ∧
    channelComplexTiltPartition prior s z (u - s, Δ) ≠ 0 ∧
    Integrable (channelComplexTiltDensity prior s z (u - s, Δ)) (Channel.posterior prior s z) ∧
    (∫ x, channelComplexTiltDensity prior s z (u - s, Δ) x ∂Channel.posterior prior s z) = 1 ∧
    ‖channelComplexTiltMean prior s z (u - s, Δ) - Complex.exp (u - s) •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      fineLocalMeanTimeConstant c C * (fineEllipseConstant ρ * h) * (d₁ * Real.sqrt d₁) +
        fineLocalMeanSpaceConstant c C * ‖Δ‖ * d₁ ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z (u - s, Δ)) ≤
      fineLocalCovConstant c C * d₁ := by
  have hd₁0 : 0 < d₁ := by linarith
  have hp := fineLocalDomain_ellipse_mem (s := s) hh hρ hd₁0 hmargin hu hΔ
  have hctrl := fineLocal_control prior s z hc hC hd₁ hm hp
  obtain ⟨hb1, hb2⟩ := fineLocal_bounds prior s z hc hC hd₁ hm hp
  have hnorm : ‖u - (s : ℂ)‖ ≤ fineEllipseConstant ρ * h := by
    have h0 := panelEllipse_norm_sub_left_le (by linarith : s < s + h) hρ hu
    rwa [show s + h - s = h by ring] at h0
  refine ⟨fineLocalDomain_subset_working hc hC hd₁ hp, hctrl.2.2.1, hctrl.2.2.2.1, hctrl.2.2.2.2,
    hb1.trans ?_, hb2⟩
  have hA : 0 ≤ fineLocalMeanTimeConstant c C * (d₁ * Real.sqrt d₁) := by
    unfold fineLocalMeanTimeConstant
    have : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    have : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
    have : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hnorm hA]

/-- The same, for real `u ∈ [s,s+h]` and real `Δ`: the actual real posterior at the Euler point
satisfies the bounds with `|τ| = u - s ≤ h`. -/
theorem fineLocal_interval_real_bounds (s u : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d₁ h : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hm : LocalMoments prior s z c C d₁)
    (hu : u ∈ Set.Icc s (s + h)) (hmargin : h * d₁ ≤ fineLocalRadius c C)
    (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁) :
    ‖Channel.posteriorMean prior u (channelEulerPoint prior s (u - s) z Δ) -
        Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤
      fineLocalMeanTimeConstant c C * h * (d₁ * Real.sqrt d₁) +
        fineLocalMeanSpaceConstant c C * ‖Δ‖ * d₁ ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (channelEulerPoint prior s (u - s) z Δ))) ≤
      fineLocalCovConstant c C * d₁ := by
  have hd₁0 : 0 < d₁ := by linarith
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτh : u - s ≤ h := by linarith [hu.2]
  have hτ : |u - s| ≤ fineLocalRadius c C / d₁ := by
    rw [abs_of_nonneg hτ0, le_div_iff₀ hd₁0]
    nlinarith
  obtain ⟨h1, h2⟩ := fineLocal_real_bounds prior s (u - s) z Δ hc hC hd₁ hm hτ hΔ
  rw [show s + (u - s) = u by ring] at h1 h2
  refine ⟨h1.trans ?_, h2⟩
  have hA : 0 ≤ fineLocalMeanTimeConstant c C * (d₁ * Real.sqrt d₁) := by
    unfold fineLocalMeanTimeConstant
    have : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    have : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    positivity
  rw [abs_of_nonneg hτ0]
  nlinarith [mul_le_mul_of_nonneg_left hτh hA]

/-- Corollary for the fixed and algorithmic ellipse parameters `1 ≤ ρ ≤ 21/20` (`ρ_* = 1.04`, `ρ_J`):
the margin `h d₁ ≤ c₁/2` places the whole ellipse `E_ρ([s,s+h])` in the neighbourhood, and the mean
offset is at most `2 A h d₁^{3/2} + B |Δ| d₁`. -/
theorem fineLocal_ellipse_bounds_of_half (s : ℝ) (z : EuclideanSpace ℝ ι) {c C d₁ h ρ : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁) (hh : 0 < h) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 21 / 20)
    (hm : LocalMoments prior s z c C d₁) (hhd : h * d₁ ≤ fineLocalRadius c C / 2)
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) {Δ : EuclideanSpace ℂ ι}
    (hΔ : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d₁) :
    ((u - s, Δ) : EulerTiltParameter ι) ∈ eulerTiltWorkingDomain (C * d₁) c ∧
    channelComplexTiltPartition prior s z (u - s, Δ) ≠ 0 ∧
    ‖channelComplexTiltMean prior s z (u - s, Δ) - Complex.exp (u - s) •
      realEuclideanComplexification (Channel.posteriorMean prior s z)‖ ≤
      fineLocalMeanTimeConstant c C * (2 * h) * (d₁ * Real.sqrt d₁) +
        fineLocalMeanSpaceConstant c C * ‖Δ‖ * d₁ ∧
    complexFrobeniusNorm (channelComplexTiltCovariance prior s z (u - s, Δ)) ≤
      fineLocalCovConstant c C * d₁ := by
  have hd₁0 : 0 < d₁ := by linarith
  have hmargin := fineEllipse_margin_of_half hh hρ hρ1 hd₁0 hhd
  obtain ⟨h1, h2, _, _, h5, h6⟩ := fineLocal_ellipse_bounds prior s z hc hC hd₁ hh hρ1 hm hmargin hu hΔ
  refine ⟨h1, h2, h5.trans ?_, h6⟩
  have hA : 0 ≤ fineLocalMeanTimeConstant c C * (d₁ * Real.sqrt d₁) := by
    unfold fineLocalMeanTimeConstant
    have : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    have : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    positivity
  have h2c := fineEllipseConstant_le_two hρ hρ1
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c hh.le) hA]

end SqrtDiffusion.Posterior
