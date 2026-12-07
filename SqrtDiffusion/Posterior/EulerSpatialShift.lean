import SqrtDiffusion.Posterior.EulerTiltRecentering

/-! The actual real spatial Euler tilt discharges the positive-weight recentering hypotheses. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → EuclideanSpace ℝ ι}

/-- The actual real likelihood for zero time offset and real spatial displacement. -/
def realEulerSpatialDensity (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι)
    (Δ : EuclideanSpace ℝ ι) (x : Ω) : ℝ :=
  Real.exp ⟪Δ, U x⟫ / ∫ y, Real.exp ⟪Δ, U y⟫ ∂μ

/-- This real spatial density is exactly the complex Euler normalized density at time zero. -/
theorem realEulerSpatialDensity_complexification (Δ : EuclideanSpace ℝ ι) (x : Ω) :
    (realEulerSpatialDensity μ U Δ x : ℂ) = normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent 0 (realEuclideanComplexification Δ) (0 : EuclideanSpace ℝ ι) (U y))) x := by
  have heq (y : Ω) : Complex.exp (eulerTiltExponent 0 (realEuclideanComplexification Δ) (0 : EuclideanSpace ℝ ι) (U y)) =
      (Real.exp ⟪Δ, U y⟫ : ℂ) := by
    simp [eulerTiltExponent, complexBilinearRealDot_complexification, Complex.ofReal_exp]
  simp only [normalizedDensity, partition, heq, integral_complex_ofReal, realEulerSpatialDensity,
    Complex.ofReal_div]

/-- The same identity holds for every real residual, which drops out at time zero. -/
theorem realEulerSpatialDensity_eq_normalized_eulerTilt (r Δ : EuclideanSpace ℝ ι) (x : Ω) :
    (realEulerSpatialDensity μ U Δ x : ℂ) = normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent 0 (realEuclideanComplexification Δ) r (U y))) x := by
  have heq (y : Ω) : eulerTiltExponent 0 (realEuclideanComplexification Δ) r (U y) =
      eulerTiltExponent 0 (realEuclideanComplexification Δ) (0 : EuclideanSpace ℝ ι) (U y) := by
    simp [eulerTiltExponent]
  simp only [heq]
  exact realEulerSpatialDensity_complexification Δ x

theorem measurable_realEulerSpatialDensity (Δ : EuclideanSpace ℝ ι) (hU : Measurable U) :
    Measurable (realEulerSpatialDensity μ U Δ) :=
  ((continuous_const.inner continuous_id).measurable.comp hU).exp.div_const _

/-- Real positivity, normalization, L² membership and its bound all follow from the actual Euler tilt. -/
theorem realEulerSpatialDensity_control [IsProbabilityMeasure μ]
    (r Δ : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => Real.exp ⟪Δ, U x⟫) μ ∧
    1 / 2 ≤ (∫ x, Real.exp ⟪Δ, U x⟫ ∂μ) ∧
    (∀ x, 0 < realEulerSpatialDensity μ U Δ x) ∧
    (∫ x, realEulerSpatialDensity μ U Δ x ∂μ) = 1 ∧
    MemLp (realEulerSpatialDensity μ U Δ) 2 μ ∧
    (∫ x, ‖realEulerSpatialDensity μ U Δ x‖ ^ 2 ∂μ) ≤ 4 := by
  let p : EulerTiltParameter ι := (0, realEuclideanComplexification Δ)
  have hτ : ‖p.1‖ ≤ eulerTiltCommonRadius c / K := by
    dsimp [p]
    rw [norm_zero]
    exact div_nonneg (eulerTiltCommonRadius_pos hc).le (by linarith)
  have hΔ' : ‖p.2‖ ≤ eulerTiltCommonRadius c / Real.sqrt K := by
    simpa only [p, realEuclideanComplexification.norm_map] using hΔ
  have hcontrol := eulerTilt_partition_control r hU hK hc hτ hΔ' hexp hmoment
  have heq (y : Ω) : Complex.exp (eulerTiltExponent p.1 p.2 r (U y)) = (Real.exp ⟪Δ, U y⟫ : ℂ) := by
    simp [p, eulerTiltExponent, complexBilinearRealDot_complexification, Complex.ofReal_exp]
  have hi : Integrable (fun x => Real.exp ⟪Δ, U x⟫) μ := by
    have h := hcontrol.1.re
    convert h using 1
    funext x
    rw [heq]
    rfl
  have hZ : 1 / 2 ≤ (∫ x, Real.exp ⟪Δ, U x⟫ ∂μ) := by
    have h := hcontrol.2.1
    simp only [partition, heq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
    have hn : 0 ≤ (∫ x, Real.exp ⟪Δ, U x⟫ ∂μ) := integral_nonneg (fun x => Real.exp_nonneg _)
    simpa only [abs_of_nonneg hn] using h
  have hZpos : 0 < (∫ x, Real.exp ⟪Δ, U x⟫ ∂μ) := by linarith
  have hnorm : (∫ x, realEulerSpatialDensity μ U Δ x ∂μ) = 1 := by
    simp only [realEulerSpatialDensity, integral_div]
    exact div_self hZpos.ne'
  let H := normalizedDensity μ (fun y => Complex.exp (eulerTiltExponent p.1 p.2 r (U y)))
  have hcast (x : Ω) : (realEulerSpatialDensity μ U Δ x : ℂ) = H x :=
    realEulerSpatialDensity_eq_normalized_eulerTilt r Δ x
  have hnormEq (x : Ω) : ‖realEulerSpatialDensity μ U Δ x‖ = ‖H x‖ := by
    rw [← hcast, Complex.norm_real]
  have hL2 := memLp_normalized_eulerTiltWeight r hU hK hc hτ hΔ' hexp
  have hrealL2 : MemLp (realEulerSpatialDensity μ U Δ) 2 μ :=
    hL2.of_le (measurable_realEulerSpatialDensity Δ hU).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (hnormEq x).le))
  have hsq := integral_sq_norm_normalized_eulerTiltWeight_le_four r hU hK hc hτ hΔ' hexp hmoment
  refine ⟨hi, hZ, fun x => div_pos (Real.exp_pos _) hZpos, hnorm, hrealL2, ?_⟩
  simpa only [hnormEq] using hsq

/-- Actual real spatial Euler law and its actual mean satisfy the shifted exponential estimate. -/
theorem realEulerSpatialMeasure_recentered_exponential_bound [IsProbabilityMeasure μ]
    (r Δ : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hΔ : ‖Δ‖ ≤ eulerTiltCommonRadius c / Real.sqrt K)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let ν := positiveWeightMeasure μ (realEulerSpatialDensity μ U Δ)
    let ζ := ∫ x, U x ∂ν
    IsProbabilityMeasure ν ∧ Integrable U ν ∧
    Integrable (fun x => Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ))) ν ∧
    (∫ x, Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂ν) ≤
      Real.exp ((17 + c) * K) := by
  obtain ⟨_, _, hpos, hnorm, hL2, hsq⟩ := realEulerSpatialDensity_control r Δ hU hK hc hΔ hexp hmoment
  have hΔone : ‖Δ‖ ≤ 1 := by
    have hsK : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK
    have h := (le_div_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < K))).mp hΔ
    have hR := eulerTiltCommonRadius_le_one c
    nlinarith [norm_nonneg Δ]
  exact positiveWeightMeasure_recentered_exponential_bound r Δ hΔone hU
    (measurable_realEulerSpatialDensity Δ hU) hL2 hsq
    (Filter.Eventually.of_forall (fun x => (hpos x).le)) hnorm hK hc hexp hmoment

end SqrtDiffusion.Posterior
