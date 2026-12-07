import SqrtDiffusion.Simulation.ClippedAcceptance
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation

noncomputable def clipTwo (u : ℝ) : ℝ := min 2 (max 0 u)

theorem clipTwo_eq_two_mul_clippedAcceptance (u : ℝ) :
    clipTwo u = 2 * clippedAcceptance u := by
  unfold clipTwo clippedAcceptance
  ring

theorem continuous_clipTwo : Continuous clipTwo :=
  continuous_const.min (continuous_const.max continuous_id)

theorem clipTwo_nonneg (u : ℝ) : 0 ≤ clipTwo u :=
  le_min (by norm_num) (le_max_left _ _)

theorem clipTwo_le_two (u : ℝ) : clipTwo u ≤ 2 := min_le_left _ _

theorem clipTwo_error_le_rpow (u p : ℝ) (hp : 1 ≤ p) :
    |clipTwo u - u| ≤ Real.rpow |u - 1| p := by
  by_cases hu0 : u < 0
  · have hu1 : u - 1 ≤ 0 := by linarith
    have hv : 1 ≤ |u - 1| := by rw [abs_of_nonpos hu1]; linarith
    have hc : clipTwo u = 0 := by simp [clipTwo, max_eq_left hu0.le]
    rw [hc, zero_sub, abs_neg, abs_of_neg hu0]
    exact (by rw [abs_of_nonpos hu1]; linarith : -u ≤ |u - 1|).trans
      (Real.self_le_rpow_of_one_le hv hp)
  · have hu0 : 0 ≤ u := le_of_not_gt hu0
    by_cases hu2 : u ≤ 2
    · have hc : clipTwo u = u := by simp [clipTwo, max_eq_right hu0, min_eq_right hu2]
      rw [hc, sub_self, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · have hu2 : 2 < u := lt_of_not_ge hu2
      have hu1 : 0 ≤ u - 1 := by linarith
      have hv : 1 ≤ |u - 1| := by rw [abs_of_nonneg hu1]; linarith
      have hc : clipTwo u = 2 := by simp [clipTwo, max_eq_right hu0, min_eq_left hu2.le]
      rw [hc, abs_of_nonpos (by linarith : 2-u ≤ 0)]
      exact (by rw [abs_of_nonneg hu1]; linarith : -(2-u) ≤ |u-1|).trans
        (Real.self_le_rpow_of_one_le hv hp)

theorem integrable_clipTwo {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → ℝ) (hU : Measurable U) :
    Integrable (fun s => clipTwo (U s)) μ := by
  apply Integrable.mono' (integrable_const (2 : ℝ))
    (continuous_clipTwo.measurable.comp hU).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (clipTwo_nonneg _)] using clipTwo_le_two (U s)

theorem integral_clipTwo_error_le_rpow
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hU : Measurable U)
    {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hmem : MemLp (fun s => U s - 1) (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm (fun s => U s - 1) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b) :
    Integrable (fun s => clipTwo (U s)) μ ∧
    Integrable (fun s => clipTwo (U s) - U s) μ ∧
    Integrable (fun s => |clipTwo (U s) - U s|) μ ∧
    (∫ s, |clipTwo (U s) - U s| ∂μ) ≤ Real.rpow b p := by
  have hp0 : 0 < p := by linarith
  have hIU : Integrable U μ := by
    have := (hmem.integrable (ENNReal.one_le_ofReal.mpr hp)).add (integrable_const (1 : ℝ))
    convert this using 1
    ext s
    simp only [Pi.add_apply]
    ring
  have hIC := integrable_clipTwo μ U hU
  have hIE := (hIC.sub hIU).abs
  refine ⟨hIC, hIC.sub hIU, hIE, ?_⟩
  have hIP : Integrable (fun s => |U s - 1| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hroot := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal p) (by positivity) ENNReal.ofReal_ne_top hmem.aestronglyMeasurable
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at hroot
  have hbound : lpNorm (fun s => U s - 1) (ENNReal.ofReal p) μ ≤ b := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq (ENNReal.toReal_ofReal hb)
  have hmoment : (∫ s, |U s - 1| ^ p ∂μ) ≤ b ^ p := by
    have hh := Real.rpow_le_rpow lpNorm_nonneg hbound hp0.le
    rw [hroot, ← Real.rpow_mul (integral_nonneg (fun s => by positivity)),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hh
    exact hh
  exact (integral_mono hIE hIP (fun s => clipTwo_error_le_rpow (U s) p hp)).trans hmoment

theorem integral_clippedAcceptance_ge_of_clipTwo_error
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hU : Measurable U)
    (hIU : Integrable U μ) (hmean : (∫ s, U s ∂μ) = 1)
    {δ : ℝ} (_hδ : 0 ≤ δ)
    (herrorInt : Integrable (fun s => |clipTwo (U s) - U s|) μ)
    (herror : (∫ s, |clipTwo (U s) - U s| ∂μ) ≤ δ) :
    Integrable (fun s => clippedAcceptance (U s)) μ ∧
    (1 - δ) / 2 ≤ ∫ s, clippedAcceptance (U s) ∂μ := by
  have hIC := integrable_clipTwo μ U hU
  have hIA : Integrable (fun s => clippedAcceptance (U s)) μ := by
    simpa only [clippedAcceptance, clipTwo] using hIC.div_const 2
  refine ⟨hIA, ?_⟩
  have he := integral_mono (hIC.sub hIU).neg herrorInt
    (fun s => neg_le_abs (clipTwo (U s) - U s))
  simp only [Pi.neg_apply, Pi.sub_apply] at he
  rw [integral_neg, integral_sub hIC hIU, hmean] at he
  have hc : (∫ s, clippedAcceptance (U s) ∂μ) = (∫ s, clipTwo (U s) ∂μ) / 2 := by
    simp only [clippedAcceptance, clipTwo, integral_div]
  rw [hc]
  linarith

theorem clippedAcceptedMass_ge_one_third_of_mean_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hU : Measurable U)
    (hIU : Integrable U μ) (hmean : (∫ s, U s ∂μ) = 1)
    {p : ℝ} (hp : 2 ≤ p)
    (hmem : MemLp (fun s => U s - 1) (ENNReal.ofReal p) μ)
    (hnorm : eLpNorm (fun s => U s - 1) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (1 / 4 : ℝ)) :
    ENNReal.ofReal (1 / 3 : ℝ) ≤ clippedAcceptedMass μ U := by
  have hc := integral_clipTwo_error_le_rpow μ U hU (by linarith : 1 ≤ p)
    (by norm_num : 0 ≤ (1/4 : ℝ)) hmem hnorm
  have ha := integral_clippedAcceptance_ge_of_clipTwo_error μ U hU hIU hmean
    (Real.rpow_nonneg (by norm_num : 0 ≤ (1/4 : ℝ)) p) hc.2.2.1 hc.2.2.2
  have hb : (1 / 4 : ℝ) ^ p ≤ 1 / 16 := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (1/4 : ℝ))
      (by norm_num : (1/4 : ℝ) ≤ 1) hp
    norm_num [Real.rpow_two] at this ⊢
    exact this
  rw [clippedAcceptedMass, ← ofReal_integral_eq_lintegral_ofReal ha.1
    (Filter.Eventually.of_forall (fun s => clippedAcceptance_nonneg (U s)))]
  apply ENNReal.ofReal_le_ofReal
  linarith [ha.2]

end SqrtDiffusion.Simulation
