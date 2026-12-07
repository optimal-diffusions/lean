import SqrtDiffusion.Corrector.NovemberExactClippedComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod

/-! The Gaussian overflow consumes a uniform real-order moment. Tonelli
is used before claiming Bochner integrability of the complete path loss. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

theorem squaredOverflow_le_rpow {R r p : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hp : 2 ≤ p) :
    (max (r-R) 0)^2 ≤ r^p / R^(p-2) := by
  by_cases h : r ≤ R
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact (by norm_num : (0:ℝ)^2 = 0).trans_le (div_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg hR.le _))
  · have hlt := lt_of_not_ge h
    have hrp := lt_trans hR hlt
    have hPow : 0 < R^(p-2) := Real.rpow_pos_of_pos hR _
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    apply (le_div_iff₀ hPow).mpr
    have ha : (r-R)^2 ≤ r^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) (sub_le_self _ hR.le) 2
    have hb : R^(p-2) ≤ r^(p-2) := Real.rpow_le_rpow hR.le hlt.le (sub_nonneg.mpr hp)
    calc
      (r-R)^2*R^(p-2) ≤ r^2*r^(p-2) := mul_le_mul ha hb hPow.le (sq_nonneg r)
      _ = r^p := by rw [← Real.rpow_two r,← Real.rpow_add hrp]; congr 1; ring

theorem overflow_scale_sixteen {R p : ℝ} (hR : 0 < R) :
    (R/16)^p / R^(p-2) = R^2*(16:ℝ)^(-p) := by
  rw [Real.div_rpow hR.le (by norm_num),Real.rpow_sub hR,Real.rpow_two,Real.rpow_neg (by norm_num)]
  have h1 := (Real.rpow_pos_of_pos hR p).ne'
  have h2 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) p).ne'
  field_simp

set_option maxHeartbeats 1800000 in
/-- The true time-integrated overflow is integrable and obeys the exact
moment bound. No pointwise time truncation or expectation is skipped. -/
theorem integrated_squaredOverflow_of_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h R p M : ℝ} (hh : 0 ≤ h) (hR : 0 < R) (hp : 2 ≤ p) (hM : 0 ≤ M)
    (r : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry r)) (hr : ∀ t w, 0 ≤ r t w)
    (hPath : ∀ w, IntegrableOn (fun t => (max (r t w-R) 0)^2) (Icc 0 h))
    (hMom : ∀ᵐ t ∂(volume.restrict (Icc 0 h)),
      Integrable (fun w => r t w ^ p) μ ∧ (∫ w, r t w ^ p ∂μ) ≤ M) :
    let loss := fun w => ∫ t in Icc 0 h, (max (r t w-R) 0)^2
    Integrable loss μ ∧ (∫ w, loss w ∂μ) ≤ h*(M/R^(p-2)) := by
  let ν := volume.restrict (Icc (0:ℝ) h)
  let g := fun t w => (max (r t w-R) 0)^2
  let loss := fun w => ∫ t, g t w ∂ν
  have hg : Measurable (Function.uncurry g) := ((hm.sub_const R).max measurable_const).pow_const 2
  have hg0 (t : ℝ) (w : Ω) : 0 ≤ g t w := sq_nonneg _
  have hl : Measurable loss := hg.stronglyMeasurable.integral_prod_left.measurable
  have hl0 (w : Ω) : 0 ≤ loss w := integral_nonneg (fun t => hg0 t w)
  have hTon : (∫⁻ w, ENNReal.ofReal (loss w) ∂μ) =
      ∫⁻ t, ∫⁻ w, ENNReal.ofReal (g t w) ∂μ ∂ν := by
    have hL (w : Ω) : ENNReal.ofReal (loss w) = ∫⁻ t, ENNReal.ofReal (g t w) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (hPath w) (.of_forall fun t => hg0 t w)
    simp_rw [hL]
    exact lintegral_lintegral_swap (hg.comp measurable_swap).ennreal_ofReal.aemeasurable
  have hb : (∫⁻ t, ∫⁻ w, ENNReal.ofReal (g t w) ∂μ ∂ν) ≤
      ENNReal.ofReal (h*(M/R^(p-2))) := by
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (M/R^(p-2)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hMom] with t ht
        have hpt (w : Ω) : g t w ≤ r t w ^ p / R^(p-2) :=
          squaredOverflow_le_rpow hR (hr t w) hp
        have hUpper : Integrable (fun w => r t w ^ p / R^(p-2)) μ :=
          ht.1.div_const _
        have hIt : Integrable (g t) μ :=
          hUpper.mono' ((hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            (.of_forall fun w => by rw [Real.norm_of_nonneg (hg0 t w)]; exact hpt w)
        rw [← ofReal_integral_eq_lintegral_ofReal hIt (.of_forall fun w => hg0 t w)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ∫ w, r t w ^ p / R^(p-2) ∂μ := integral_mono hIt hUpper hpt
          _ ≤ _ := by
            rw [integral_div]
            exact div_le_div_of_nonneg_right ht.2 (Real.rpow_nonneg hR.le _)
      _ = _ := by
        rw [lintegral_const]
        have hv : ν univ = ENNReal.ofReal h := by
          simp [ν,Real.volume_Icc,sub_zero]
        rw [hv,← ENNReal.ofReal_mul (div_nonneg hM (Real.rpow_nonneg hR.le _)),mul_comm]
  have hfinite : HasFiniteIntegral loss μ := by
    apply (hasFiniteIntegral_iff_ofReal (.of_forall hl0)).mpr
    rw [hTon]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable loss μ := ⟨hl.aestronglyMeasurable,hfinite⟩
  refine ⟨hI,?_⟩
  have hz : ENNReal.ofReal (∫ w, loss w ∂μ) ≤ ENNReal.ofReal (h*(M/R^(p-2))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall hl0),hTon]
    exact hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh
    (div_nonneg hM (Real.rpow_nonneg hR.le _)))).mp hz

end SqrtDiffusion.Corrector.November
