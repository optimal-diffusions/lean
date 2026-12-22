import SqrtDiffusion.CurrentUpper.ClippingFourth

/-! Time integration of the fourth overflow uses Tonelli before claiming
Bochner integrability of the path functional. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 1800000 in
/-- The true time-integrated fourth overflow is integrable and obeys the exact
moment bound. No pointwise time truncation or expectation is skipped. -/
theorem integrated_fourthOverflow_of_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h R p M : ℝ} (hh : 0 ≤ h) (hR : 0 < R) (hp : 4 ≤ p) (hM : 0 ≤ M)
    (r : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry r)) (hr : ∀ t w, 0 ≤ r t w)
    (hPath : ∀ w, IntegrableOn (fun t => (max (r t w-R) 0)^4) (Icc 0 h))
    (hMom : ∀ᵐ t ∂(volume.restrict (Icc 0 h)),
      Integrable (fun w => r t w ^ p) μ ∧ (∫ w, r t w ^ p ∂μ) ≤ M) :
    let loss := fun w => ∫ t in Icc 0 h, (max (r t w-R) 0)^4
    Integrable loss μ ∧ (∫ w, loss w ∂μ) ≤ h*(M/R^(p-4)) := by
  let ν := volume.restrict (Icc (0:ℝ) h)
  let g := fun t w => (max (r t w-R) 0)^4
  let loss := fun w => ∫ t, g t w ∂ν
  have hg : Measurable (Function.uncurry g) := ((hm.sub_const R).max measurable_const).pow_const 4
  have hg0 (t : ℝ) (w : Ω) : 0 ≤ g t w := by dsimp only [g]; positivity
  have hl : Measurable loss := hg.stronglyMeasurable.integral_prod_left.measurable
  have hl0 (w : Ω) : 0 ≤ loss w := integral_nonneg (fun t => hg0 t w)
  have hTon : (∫⁻ w, ENNReal.ofReal (loss w) ∂μ) =
      ∫⁻ t, ∫⁻ w, ENNReal.ofReal (g t w) ∂μ ∂ν := by
    have hL (w : Ω) : ENNReal.ofReal (loss w) = ∫⁻ t, ENNReal.ofReal (g t w) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (hPath w) (.of_forall fun t => hg0 t w)
    simp_rw [hL]
    exact lintegral_lintegral_swap (hg.comp measurable_swap).ennreal_ofReal.aemeasurable
  have hb : (∫⁻ t, ∫⁻ w, ENNReal.ofReal (g t w) ∂μ ∂ν) ≤
      ENNReal.ofReal (h*(M/R^(p-4))) := by
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (M/R^(p-4)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hMom] with t ht
        have hpt (w : Ω) : g t w ≤ r t w ^ p / R^(p-4) :=
          fourthOverflow_le_rpow hR (hr t w) hp
        have hUpper : Integrable (fun w => r t w ^ p / R^(p-4)) μ :=
          ht.1.div_const _
        have hIt : Integrable (g t) μ :=
          hUpper.mono' ((hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            (.of_forall fun w => by rw [Real.norm_of_nonneg (hg0 t w)]; exact hpt w)
        rw [← ofReal_integral_eq_lintegral_ofReal hIt (.of_forall fun w => hg0 t w)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ∫ w, r t w ^ p / R^(p-4) ∂μ := integral_mono hIt hUpper hpt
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
  have hz : ENNReal.ofReal (∫ w, loss w ∂μ) ≤ ENNReal.ofReal (h*(M/R^(p-4))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall hl0),hTon]
    exact hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh
    (div_nonneg hM (Real.rpow_nonneg hR.le _)))).mp hz


end SqrtDiffusion.CurrentUpper
