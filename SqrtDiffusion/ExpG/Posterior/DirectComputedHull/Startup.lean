import SqrtDiffusion.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# The computed Euler iterate as a uniformly weighted hull (T5 item 3, part 9)

The computed Euler iterate `Z^E_{m̂}(t) = z + (e^{t-s} - 1) m̂` (the iterate `Z^{[0]}` and the coarse startup
interval `[s, s + h 2^{-J}]`, where the hull weights `ς_{j,r,±}(u)` are not available since the interval lies
outside every panel ellipse) is handled as in `CoarseStartupHull`, with the computed anchor.  For the zero
coefficient array all `2J²` computed auxiliary points coincide with the computed Euler look-ahead point
`Z^E_{m̂}(u₊)`, so the exponent of the actual real tilt at `(t - s, (e^{t-s} - 1) δ)` is the hull with the
uniform weights `ς(t)/(2J²)` and the Euler offset term `c_t ⟨r̂_s, U⟩`.  The one-time computed hull control
then gives the real-time exponential moment `eq:exp-moment` at the computed Euler point.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

open Predictor

/-- **Real-time exponential moment at the computed Euler iterate** (`lem:computed-neighborhood`(b) for
`Z^{[0]}` and the startup interval).  For `s < t ≤ s + h`, tests at the computed Euler look-ahead point
(the family `directComputedAuxPoint … 0`, the `2J²` copies of `Z^E_{m̂}(u₊)`) and the starting point, the
cache error `E_c` and the scalar tilt guard with `34 h²`, the posterior at `(t, Z^E_{m̂}(t))` satisfies
`eq:exp-moment` with exponent `(ϑ/90)` and budget `3K + E_c²`, `K = E_c²/480 + log 4 + B̂`. -/
theorem directComputed_euler_exp_moment {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t : ℝ}
    (hst : s < t) (hth : t ≤ s + h) {z mhat : EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15)) :
    PosteriorExpMoment prior t (Predictor.directEulerCurve s z mhat t) ((ϑ/90))
      (3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec) + Ec ^ 2) := by
  set y : ℝ := (Predictor.hullTotalWeight s h (t : ℂ)).re with hy
  have hςy : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ) := by
    rw [hy, hullTotalWeight_ofReal, Complex.ofReal_re]
  have hy1 : y ≤ (t - s) / (3 * h) := Predictor.hullTotalWeight_real_le_time hh hst.le hth
  have hy3 : y ≤ 1 / 3 := by
    refine hy1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hy0 : 0 < y := by
    rw [hy, hullTotalWeight_ofReal, Complex.ofReal_re]
    have h6 := exp_six_mul_sub_one_pos hh
    have : 1 < Real.exp (t - s) := Real.one_lt_exp_iff.mpr (by linarith)
    apply div_pos _ h6
    nlinarith
  -- admissible coefficients
  have hσ : HullCoefficients (startupHullWeights J y) (Predictor.hullEulerOffset s h (t : ℂ))
      (17 * ‖(t : ℂ) - (s : ℂ)‖ * h) := by
    refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
    · simp only [startupHullWeights, Complex.ofReal_re]
      positivity
    · simp only [startupHullWeights, Complex.ofReal_im, Complex.ofReal_re, abs_zero]
      positivity
    · rw [sum_startupHullWeights J hJ y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
      linarith
    · have hn : ‖(t : ℂ) - (s : ℂ)‖ ≤ 2001 / 2000 * h := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith
      exact norm_hullEulerOffset_le hh h3 hn
  have hcn : ‖Predictor.hullEulerOffset s h (t : ℂ)‖ ≤ 34 * h ^ 2 := by
    have hn : ‖(t : ℂ) - (s : ℂ)‖ ≤ h := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have h1 := hσ.c_le
    nlinarith [mul_le_mul_of_nonneg_right hn hh.le, sq_nonneg h]
  have hB := one_le_retainedTrajCCBudget (Ec := Ec) hT
  have hϑp := hT.theta_pos
  have hϑ1 := hT.theta_le
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hlog : 0 ≤ Real.log (16 / (((4*ϑ/15)) * min 1 L)) := by
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcpt : 64 * ‖Predictor.hullEulerOffset s h (t : ℂ)‖ * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num))
      (by linarith)).trans hc
  have hcn2 : ‖Predictor.hullEulerOffset s h (t : ℂ)‖ ≤ (ϑ/15) := by
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (t : ℂ))]
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  obtain ⟨hi, hb⟩ := retainedTrajCC_exp_moment_exact_residual hT hmhat hσ hcpt
    (θ := (2*ϑ/15)) (by positivity) (by linarith)
  have hdens := (directComputed_startup_likelihood_eq prior hJ s hh hC hρ hςy hy0.ne' z mhat)
  obtain ⟨hI, hB'⟩ := real_tilt_exp_moment_of_weighted (prior := prior) s (t - s) z _ _ hdens
    hi hb
  have hpt : channelEulerPoint prior s (t - s) z
      ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) =
      Predictor.directEulerCurve s z mhat t := by
    unfold channelEulerPoint Predictor.directEulerCurve
    module
  rw [hpt, show s + (t - s) = t by ring] at hI hB'
  have hv : Real.exp (t - s) ≤ 2 := by
    calc Real.exp (t - s) ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hδ : ‖channelPosteriorPairDisplacement prior s t z (Predictor.directEulerCurve s z mhat t)‖ ≤
      Ec := by
    have e : channelPosteriorPairDisplacement prior s t z (Predictor.directEulerCurve s z mhat t) =
        (Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z) := by
      unfold channelPosteriorPairDisplacement Predictor.directEulerCurve
      module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [Real.one_le_exp (by linarith : (0:ℝ) ≤ t - s)])]
    calc (Real.exp (t - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
        ≤ 1 * Ec := mul_le_mul (by linarith) hmhat (norm_nonneg _) (by norm_num)
      _ = Ec := one_mul _
  have hK : 0 ≤ ((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hmom : (∫ y, Real.exp (((2*ϑ/15)) * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t (Predictor.directEulerCurve s z mhat t)) ≤
      Real.exp (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec) := by
    refine hB'.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    ring
  have := posteriorExpMoment_of_common_centre prior s t z (Predictor.directEulerCurve s z mhat t)
    (c₀ := (2*ϑ/15)) (K := ((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget ϑ L D Q δ Ec)
    (δ := Ec) (by positivity) (by linarith) hK hst.le hv hδ hI hmom
  rw [show (2 * ϑ / 15 / 12 : ℝ) = ϑ / 90 by ring] at this
  exact this

/-- **Covariance at the computed Euler point** (`eq:trajectory-bounds` for `Z^{[0]}` at real times in
`(s, s + h]`).  As `hullLikelihood_real_euler_covariance_le` for the exact Euler trajectory, with the
tilt parameter `(t - s, (e^{t-s} - 1)(m̂ - m_s))`.  Besides the computed tests, the cache error and the guard,
the displacement `(e^{t-s} - 1) E_c` must lie in the common radius of the starting exponential moment
(`hΔ`), as the cache only enters through the Euler-tilt parameter. -/
theorem directComputed_euler_covariance_le {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t : ℝ}
    (hst : s < t) (hth : t ≤ s + h) {z mhat : EuclideanSpace ℝ ι} {L D Q δ Ec K : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))
    (hK : 1 ≤ K) (hτ : |t - s| ≤ eulerTiltCommonRadius (ϑ) / K)
    (hΔ : ‖(Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)‖ ≤
      eulerTiltCommonRadius (ϑ) / Real.sqrt K)
    (hexp : PosteriorExpMoment prior s z (ϑ) K) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t (Predictor.directEulerCurve s z mhat t))) ≤
      4 * (158 * L) := by
  set y : ℝ := (Predictor.hullTotalWeight s h (t : ℂ)).re with hy
  have hςy : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ) := by
    rw [hy, hullTotalWeight_ofReal, Complex.ofReal_re]
  have hy1 : y ≤ (t - s) / (3 * h) := Predictor.hullTotalWeight_real_le_time hh hst.le hth
  have hy3 : y ≤ 1 / 3 := by
    refine hy1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hy0 : 0 < y := by
    rw [hy, hullTotalWeight_ofReal, Complex.ofReal_re]
    have h6 := exp_six_mul_sub_one_pos hh
    have : 1 < Real.exp (t - s) := Real.one_lt_exp_iff.mpr (by linarith)
    apply div_pos _ h6
    nlinarith
  have hσ : HullCoefficients (startupHullWeights J y) (Predictor.hullEulerOffset s h (t : ℂ))
      (17 * ‖(t : ℂ) - (s : ℂ)‖ * h) := by
    refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
    · simp only [startupHullWeights, Complex.ofReal_re]
      positivity
    · simp only [startupHullWeights, Complex.ofReal_im, Complex.ofReal_re, abs_zero]
      positivity
    · rw [sum_startupHullWeights J hJ y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
      linarith
    · have hn : ‖(t : ℂ) - (s : ℂ)‖ ≤ 2001 / 2000 * h := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith
      exact norm_hullEulerOffset_le hh h3 hn
  have hcn : ‖Predictor.hullEulerOffset s h (t : ℂ)‖ ≤ 34 * h ^ 2 := by
    have hn : ‖(t : ℂ) - (s : ℂ)‖ ≤ h := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have h1 := hσ.c_le
    nlinarith [mul_le_mul_of_nonneg_right hn hh.le, sq_nonneg h]
  have hB := one_le_retainedTrajCCBudget (Ec := Ec) hT
  have hϑp := hT.theta_pos
  have hϑ1 := hT.theta_le
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hlog : 0 ≤ Real.log (16 / (((4*ϑ/15)) * min 1 L)) := by
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcpt : 64 * ‖Predictor.hullEulerOffset s h (t : ℂ)‖ * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num))
      (by linarith)).trans hc
  have hdens := (directComputed_startup_likelihood_eq prior hJ s hh hC hρ hςy hy0.ne' z mhat)
  set p : EulerTiltParameter ι := channelComplexRealParameter (t - s)
    ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) with hp
  have hτ' : ‖p.1‖ ≤ eulerTiltCommonRadius (ϑ) / K := by
    have e : p.1 = (((t - s : ℝ)) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hτ
  have hΔ' : ‖p.2‖ ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt K := by
    have e : p.2 = realEuclideanComplexification
        ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) := rfl
    rw [e, LinearIsometry.norm_map]
    exact hΔ
  have hexp' : Integrable (fun x => Real.exp ((ϑ) * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z) := hexp.1
  have hmom' : (∫ x, Real.exp ((ϑ) * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K := hexp.2
  have heq : channelComplexTiltCovariance prior s z p = fun i j => ∫ x,
      channelComplexTiltDensity prior s z p x *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x i : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) i) *
        (Complex.exp p.1 * (Channel.posteriorFluctuation prior s z x j : ℂ) -
          Complex.exp p.1 * complexWeightedMean (Channel.posterior prior s z)
            (channelComplexTiltDensity prior s z p) (Channel.posteriorFluctuation prior s z) j)
        ∂Channel.posterior prior s z := by
    funext i j
    rw [(channelComplexTiltCovariance_eq_integral prior s z hK hϑp hτ'
        hΔ' hexp' hmom' i j).2,
      channelComplexTiltCenteredMean_coordinate prior s z hK hϑp hτ'
        hΔ' hexp' i,
      channelComplexTiltCenteredMean_coordinate prior s z hK hϑp hτ'
        hΔ' hexp' j]
  have hscaled : complexFrobeniusNorm (channelComplexTiltCovariance prior s z p) =
      ‖(Complex.exp p.1) ^ 2‖ * complexFrobeniusNorm (complexCenteredSecondMoment
        (Channel.posterior prior s z) (channelComplexTiltDensity prior s z p)
        (Channel.posteriorFluctuation prior s z)) := by
    rw [heq]
    simp_rw [integral_scaled_complex_centered_secondMoment]
    rw [complexFrobeniusNorm_const_mul]
  have hcov := (retainedTrajCC_hull_control hT hmhat hσ hcpt).2.2.2.1.1
  rw [hdens] at hcov
  have hv : Real.exp (t - s) ≤ 2 := by
    calc Real.exp (t - s) ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hexp2 : ‖(Complex.exp p.1) ^ 2‖ ≤ 4 := by
    have h1 : ‖Complex.exp p.1‖ = Real.exp (t - s) := by
      simp [hp, channelComplexRealParameter, Complex.norm_exp]
    rw [norm_pow, h1]
    nlinarith [Real.exp_pos (t - s)]
  have hpt : channelEulerPoint prior s (t - s) z
      ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) =
      Predictor.directEulerCurve s z mhat t := by
    unfold channelEulerPoint Predictor.directEulerCurve
    module
  have hreal := channelComplexTiltCovariance_real prior s (t - s) z
    ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z))
  rw [hpt, show s + (t - s) = t by ring] at hreal
  have hreal' : channelComplexTiltCovariance prior s z p = fun i j =>
      ((channelCovarianceMatrix prior t (Predictor.directEulerCurve s z mhat t) i j : ℝ) : ℂ) := by
    funext i j
    exact hreal i j
  rw [sqrt_frobeniusSq_eq_complexFrobeniusNorm, ← hreal', hscaled]
  exact mul_le_mul hexp2 hcov (by unfold complexFrobeniusNorm; exact Real.sqrt_nonneg _)
    (by norm_num)

end SqrtDiffusion.RhoJ.ExpG

