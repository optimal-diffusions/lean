import SqrtDiffusion.Posterior.ChannelShiftPackage
import SqrtDiffusion.Tests.VirtualCompleteness
import SqrtDiffusion.Tests.CovarianceTest
import SqrtDiffusion.Tests.MeanDisplacementAccuracy
import SqrtDiffusion.Tests.MixedTimeSourceAccuracy
import SqrtDiffusion.Tests.EqualTimeJeffreys

/-! # Actual non-mixed posterior statistics under computed spatial shifts

The inputs below are precisely the original radius, full exponential-moment
and reference covariance conditions. Shifted covariance and mean control are
conclusions from the proved posterior shift package.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The original pre-shift conditions, without a shifted statistic conclusion. -/
structure SpatialShiftConditions (prior : Measure E) [IsProbabilityMeasure prior]
    (u c K R Lgeom : ℝ) (x Δ : E) : Prop where
  hc : 0 < c
  hK : 1 ≤ K
  hR : 0 ≤ R
  hKR : K ≤ R ^ 2
  hL : 1 ≤ Lgeom
  hΔ : ‖Δ‖ * R ≤ min (Real.log 2) (Posterior.eulerTiltCommonRadius c)
  hΔquad : ‖Δ‖ ^ 2 / c ≤ 1
  hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2
  hexp : Integrable (fun y => Real.exp (c * Posterior.channelComplexTiltStatistic prior u x y))
    (Channel.posterior prior u x)
  hmoment : (∫ y, Real.exp (c * Posterior.channelComplexTiltStatistic prior u x y)
    ∂Channel.posterior prior u x) ≤ Real.exp K
  hcov : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ Lgeom

/-- Full actual endpoint exponential moments, covariance and mean shift. -/
theorem spatialShift_actual_control (prior : Measure E) [IsProbabilityMeasure prior]
    (u c K R Lgeom : ℝ) (x Δ : E) (h : SpatialShiftConditions prior u c K R Lgeom x Δ) :
    Integrable (fun y => Real.exp ((c / 6) * Posterior.channelComplexTiltStatistic prior u (x + Δ) y))
      (Channel.posterior prior u (x + Δ)) ∧
    (∫ y, Real.exp ((c / 6) * Posterior.channelComplexTiltStatistic prior u (x + Δ) y)
      ∂Channel.posterior prior u (x + Δ)) ≤ Real.exp ((17 + c) * K) ∧
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (x + Δ))) ≤ 3 * Lgeom ∧
    ‖Channel.posteriorMean prior u (x + Δ) - Channel.posteriorMean prior u x‖ ≤ 3 * Lgeom * ‖Δ‖ := by
  have hshift := Posterior.channel_spatial_shift_control prior u c K R Lgeom h.hc h.hK h.hR h.hKR h.hL
    x Δ h.hΔ h.hΔquad h.hradius h.hexp h.hmoment h.hcov
  have hendpoint := hshift.1 1 (by simp)
  have hmean := hshift.2.1 0 (by simp) 1 (by simp)
  simpa only [one_smul, zero_smul, add_zero, sub_zero, abs_one, mul_one] using
    And.intro hendpoint.1 (And.intro hendpoint.2.1 (And.intro hendpoint.2.2 hmean))

/-- The geometric shift theorem keeps its required lower bound even for small virtual budgets. -/
theorem spatialShift_covariance_completeness (prior : Measure E) [IsProbabilityMeasure prior]
    (u c K R cVirt Ltest κ : ℝ) (x Δ : E)
    (h : SpatialShiftConditions prior u c K R (max 1 (cVirt * Ltest)) x Δ)
    (hmargin : 3 * max 1 (cVirt * Ltest) ≤ κ * Ltest / 4) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (x + Δ))) ≤ κ * Ltest / 4 :=
  (spatialShift_actual_control prior u c K R _ x Δ h).2.2.1.trans hmargin

/-- A genuine virtual covariance certificate constructs the `max` reference budget. -/
theorem spatialShift_reference_covariance_max (prior : Measure E) [IsProbabilityMeasure prior]
    (u cVirt Ltest : ℝ) (x : E)
    (hvirtual : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ cVirt * Ltest) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ max 1 (cVirt * Ltest) :=
  hvirtual.trans (le_max_right _ _)

/-- Actual Euler displacement from the already computed cache. -/
theorem computedEulerPoint_eq_shift (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z cache : E) :
    cachedEulerPoint z cache v = cachedEulerPoint z (Channel.posteriorMean prior s z) v +
      (v - 1) • (cache - Channel.posteriorMean prior s z) := by
  unfold cachedEulerPoint
  module

/-- Comparing virtual and computed targets introduces the earlier cache error once. -/
theorem meanDisplacementTarget_shift_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s v c K R Lgeom Ecache Bvirt : ℝ) (z cache : E) (hv : 1 ≤ v)
    (_hE : 0 ≤ Ecache) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ecache)
    (hshift : SpatialShiftConditions prior (s + Real.log v) c K R Lgeom
      (cachedEulerPoint z (Channel.posteriorMean prior s z) v)
      ((v - 1) • (cache - Channel.posteriorMean prior s z)))
    (hvirtual : ‖v⁻¹ • Channel.posteriorMean prior (s + Real.log v)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) v) - Channel.posteriorMean prior s z‖ ≤ Bvirt) :
    meanDisplacementTarget prior s z cache v ≤ Bvirt +
      3 * Lgeom * ‖(v - 1) • (cache - Channel.posteriorMean prior s z)‖ + Ecache := by
  have hvpos : 0 < v := by linarith
  have hinv : 0 ≤ v⁻¹ := inv_nonneg.mpr hvpos.le
  have hinv1 : v⁻¹ ≤ 1 := (inv_le_one₀ hvpos).mpr hv
  have hmean := (spatialShift_actual_control prior _ c K R Lgeom _ _ hshift).2.2.2
  rw [← computedEulerPoint_eq_shift] at hmean
  let m0 := Channel.posteriorMean prior s z
  let mE := Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z m0 v)
  let mC := Channel.posteriorMean prior (s + Real.log v) (cachedEulerPoint z cache v)
  have heq : v⁻¹ • mC - cache = (v⁻¹ • mE - m0) + v⁻¹ • (mC - mE) + (m0 - cache) := by module
  unfold meanDisplacementTarget
  change ‖v⁻¹ • mC - cache‖ ≤ _
  rw [heq]
  have hscale : ‖v⁻¹ • (mC - mE)‖ ≤ ‖mC - mE‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
    exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans_eq (one_mul _)
  have hcache' : ‖m0 - cache‖ ≤ Ecache := by simpa only [m0, norm_sub_rev] using hcache
  calc
    _ ≤ ‖v⁻¹ • mE - m0 + v⁻¹ • (mC - mE)‖ + ‖m0 - cache‖ := norm_add_le _ _
    _ ≤ (‖v⁻¹ • mE - m0‖ + ‖v⁻¹ • (mC - mE)‖) + ‖m0 - cache‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hvirtual (hscale.trans hmean)) hcache'

/-- The source small-step bound on the computed Euler displacement. -/
theorem computedEulerDisplacement_exp_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s h Ecache : ℝ) (z cache : E) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hE : 0 ≤ Ecache) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ecache) :
    ‖(Real.exp (3 * h) - 1) • (cache - Channel.posteriorMean prior s z)‖ ≤ 6 * h * Ecache := by
  have hv := exp_three_mul_scale_bounds h hh hupper
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1])]
  exact (mul_le_mul_of_nonneg_left hcache (by linarith [hv.1])).trans
    (mul_le_mul_of_nonneg_right hv.2.2.1 hE)

/-- Explicit source-like mean margin with no desired computed mean premise. -/
theorem meanDisplacementTarget_exp_shift_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s h c K R Lgeom Ecache Bvirt : ℝ) (z cache : E) (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hE : 0 ≤ Ecache) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ecache)
    (hshift : SpatialShiftConditions prior (s + Real.log (Real.exp (3 * h))) c K R Lgeom
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))
      ((Real.exp (3 * h) - 1) • (cache - Channel.posteriorMean prior s z)))
    (hvirtual : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + Real.log (Real.exp (3 * h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) - Channel.posteriorMean prior s z‖ ≤ Bvirt) :
    meanDisplacementTarget prior s z cache (Real.exp (3 * h)) ≤ Bvirt + 18 * Lgeom * h * Ecache + Ecache := by
  have htarget := meanDisplacementTarget_shift_le prior s _ c K R Lgeom Ecache Bvirt z cache
    (exp_three_mul_scale_bounds h hh hupper).1 hE hcache hshift hvirtual
  have hΔ := computedEulerDisplacement_exp_le prior s h Ecache z cache hh hupper hE hcache
  have hL : 0 ≤ 3 * Lgeom := by linarith [hshift.hL]
  apply htarget.trans
  have hmul := mul_le_mul_of_nonneg_left hΔ hL
  nlinarith only [hmul]

end SqrtDiffusion.Tests
