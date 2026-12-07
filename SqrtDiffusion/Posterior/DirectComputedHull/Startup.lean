import SqrtDiffusion.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.Posterior.CoarseStartupHull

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

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

open Predictor

theorem directComputedAuxPoint_zero_array (J : ℕ) (h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (k : HullIndex J) :
    directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0) k =
      z + (Real.exp (3 * h) - 1) • mhat := by
  simp [directComputedAuxPoint]

/-- **Uniform-weight exponent representation of the computed Euler iterate.**  At every real `t` with
`ς(t) = y ≠ 0`, the exponent of the actual tilt at `(t - s, (e^{t-s} - 1)(m̂ - m_s))` is the uniformly
weighted tested exponent at the computed Euler look-ahead point plus `c_t ⟨r̂_s, U⟩`. -/
theorem directComputed_startup_exponent_representation (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t y : ℝ}
    (hς : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ)) (hy : y ≠ 0)
    (z mhat : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z
        (channelComplexRealParameter (t - s)
          ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z))) x =
      ∑ k : HullIndex J, startupHullWeights J y k *
          ((trajTestedExponent prior s z (hullTestedTime s h)
            (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) k x : ℝ) : ℂ) +
        Predictor.hullEulerOffset s h (t : ℂ) *
          ((⟪z - mhat, Channel.posteriorFluctuation prior s z x⟫ : ℝ) : ℂ) := by
  have : NeZero J := ⟨hJ⟩
  let q : Fin J := ⟨0, Nat.pos_of_ne_zero hJ⟩
  have hς' : Predictor.hullTotalWeight s h (t : ℂ) ≠ 0 := by rw [hς]; exact_mod_cast hy
  have key := directComputed_exponent_representation prior hJ s hh hC hρ q (t : ℂ) hς' z mhat
    (fun _ _ => 0) x
  have hp : ((t : ℂ) - (s : ℂ), directComputedDisplacement J s h q (fun _ _ : Fin J =>
      (0 : EuclideanSpace ℝ ι)) (mhat - Channel.posteriorMean prior s z) (t : ℂ)) =
      channelComplexRealParameter (t - s)
        ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) := by
    have e1 : directComputedDisplacement J s h q (fun _ _ : Fin J => (0 : EuclideanSpace ℝ ι))
        (mhat - Channel.posteriorMean prior s z) (t : ℂ) =
        realEuclideanComplexification
          ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) := by
      unfold directComputedDisplacement
      rw [hullDisplacement_zero_array, zero_add, map_smul]
      have e : Complex.exp ((t : ℂ) - (s : ℂ)) - 1 = (((Real.exp (t - s) - 1 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [e, Complex.coe_smul]
    rw [e1]
    simp [channelComplexRealParameter]
  rw [hp] at key
  rw [key]
  have hf : ∀ k : HullIndex J, trajTestedExponent prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) k x =
      channelTestedExponent prior s z (s + 3 * h) (z + (Real.exp (3 * h) - 1) • mhat) x := by
    intro k
    simp only [trajTestedExponent, hullTestedTime, directComputedAuxPoint_zero_array]
  simp only [hf]
  congr 1
  have hsum : ∑ k : HullIndex J, hullWeightsAt J s h Cstar ρ q (t : ℂ) k = (y : ℂ) := by
    unfold hullWeightsAt
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Predictor.sum_directHullWeight hJ s h Cstar ρ q (t : ℂ), hς]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, sum_startupHullWeights J hJ y]

/-- The uniformly weighted computed hull likelihood is the actual real tilt density at the computed Euler
point. -/
theorem directComputed_startup_likelihood_eq (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t y : ℝ}
    (hς : Predictor.hullTotalWeight s h (t : ℂ) = (y : ℂ)) (hy : y ≠ 0)
    (z mhat : EuclideanSpace ℝ ι) :
    retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0))
        (startupHullWeights J y) (Predictor.hullEulerOffset s h (t : ℂ)) =
      channelComplexTiltDensity prior s z (channelComplexRealParameter (t - s)
        ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z))) :=
  retainedTrajCCLikelihood_eq_channelComplexTiltDensity prior s z _ _ _ _ _ _
    (fun x => directComputed_startup_exponent_representation prior hJ s hh hC hρ hς hy z mhat x)

/-- **Real-time exponential moment at the computed Euler iterate** (`lem:computed-neighborhood`(b) for
`Z^{[0]}` and the startup interval).  For `s < t ≤ s + h`, tests at the computed Euler look-ahead point
(the family `directComputedAuxPoint … 0`, the `2J²` copies of `Z^E_{m̂}(u₊)`) and the starting point, the
cache error `E_c` and the scalar tilt guard with `34 h²`, the posterior at `(t, Z^E_{m̂}(t))` satisfies
`eq:exp-moment` with exponent `1/2880` and budget `3K + E_c²`, `K = E_c²/480 + log 4 + B̂`. -/
theorem directComputed_euler_exp_moment {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t : ℝ}
    (hst : s < t) (hth : t ≤ s + h) {z mhat : EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120) :
    PosteriorExpMoment prior t (Predictor.directEulerCurve s z mhat t) (1 / 2880)
      (3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget L D Q δ Ec) + Ec ^ 2) := by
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
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hlog : 0 ≤ Real.log (16 / ((1 / 120) * min 1 L)) := by
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcpt : 64 * ‖Predictor.hullEulerOffset s h (t : ℂ)‖ * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num))
      (by linarith)).trans hc
  have hcn2 : ‖Predictor.hullEulerOffset s h (t : ℂ)‖ ≤ 1 / 480 := by
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (t : ℂ))]
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  obtain ⟨hi, hb⟩ := retainedTrajCC_exp_moment_exact_residual hT hmhat hσ hcpt
    (θ := 1 / 240) (by norm_num) (by linarith)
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
  have hK : 0 ≤ (1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget L D Q δ Ec := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hmom : (∫ y, Real.exp ((1 / 240) * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t (Predictor.directEulerCurve s z mhat t)) ≤
      Real.exp ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget L D Q δ Ec) := by
    refine hB'.trans (le_of_eq ?_)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
    ring
  have := posteriorExpMoment_of_common_centre prior s t z (Predictor.directEulerCurve s z mhat t)
    (c₀ := 1 / 240) (K := (1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 + retainedTrajCCBudget L D Q δ Ec)
    (δ := Ec) (by norm_num) (by norm_num) hK hst.le hv hδ hI hmom
  simpa only [show (1 : ℝ) / 240 / 12 = 1 / 2880 by norm_num] using this

/-- **Covariance at the computed Euler point** (`eq:trajectory-bounds` for `Z^{[0]}` at real times in
`(s, s + h]`).  As `hullLikelihood_real_euler_covariance_le` for the exact Euler trajectory, with the
tilt parameter `(t - s, (e^{t-s} - 1)(m̂ - m_s))`.  Besides the computed tests, the cache error and the guard,
the displacement `(e^{t-s} - 1) E_c` must lie in the common radius of the starting exponential moment
(`hΔ`), as the cache only enters through the Euler-tilt parameter. -/
theorem directComputed_euler_covariance_le {J : ℕ} (hJ : J ≠ 0) {s h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) {t : ℝ}
    (hst : s < t) (hth : t ≤ s + h) {z mhat : EuclideanSpace ℝ ι} {L D Q δ Ec K : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat (fun _ _ => 0)) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120)
    (hK : 1 ≤ K) (hτ : |t - s| ≤ eulerTiltCommonRadius (1 / 32) / K)
    (hΔ : ‖(Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)‖ ≤
      eulerTiltCommonRadius (1 / 32) / Real.sqrt K)
    (hexp : PosteriorExpMoment prior s z (1 / 32) K) :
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
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hlog : 0 ≤ Real.log (16 / ((1 / 120) * min 1 L)) := by
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcpt : 64 * ‖Predictor.hullEulerOffset s h (t : ℂ)‖ * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num))
      (by linarith)).trans hc
  have hdens := (directComputed_startup_likelihood_eq prior hJ s hh hC hρ hςy hy0.ne' z mhat)
  set p : EulerTiltParameter ι := channelComplexRealParameter (t - s)
    ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) with hp
  have hτ' : ‖p.1‖ ≤ eulerTiltCommonRadius (1 / 32) / K := by
    have e : p.1 = (((t - s : ℝ)) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hτ
  have hΔ' : ‖p.2‖ ≤ eulerTiltCommonRadius (1 / 32) / Real.sqrt K := by
    have e : p.2 = realEuclideanComplexification
        ((Real.exp (t - s) - 1) • (mhat - Channel.posteriorMean prior s z)) := rfl
    rw [e, LinearIsometry.norm_map]
    exact hΔ
  have hexp' : Integrable (fun x => Real.exp ((1 / 32) * channelComplexTiltStatistic prior s z x))
      (Channel.posterior prior s z) := hexp.1
  have hmom' : (∫ x, Real.exp ((1 / 32) * channelComplexTiltStatistic prior s z x)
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
    rw [(channelComplexTiltCovariance_eq_integral prior s z hK (by norm_num : (0 : ℝ) < 1 / 32) hτ'
        hΔ' hexp' hmom' i j).2,
      channelComplexTiltCenteredMean_coordinate prior s z hK (by norm_num : (0 : ℝ) < 1 / 32) hτ'
        hΔ' hexp' i,
      channelComplexTiltCenteredMean_coordinate prior s z hK (by norm_num : (0 : ℝ) < 1 / 32) hτ'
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

end SqrtDiffusion.Posterior
