import DiffusionLower.CurrentManuscript.TailObservation
import DiffusionLower.Revision20261203.CompactGaussianTailEvents

/-! The reciprocal tail retains a fixed amount of mass above an observed threshold. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

theorem tailReciprocalLaw_Ioi {a R s : ℝ} (ha : 0 < a) (haR : a < R)
    (has : a ≤ s) (hsR : s ≤ R) :
    (tailReciprocalLaw a R).real (Ioi s)=Real.log (R/s)/Real.log (R/a) := by
  have hs : 0 < s := ha.trans_le has
  have hR : 0 < R := ha.trans haR
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hlog : 0 ≤ Real.log (R/s) := Real.log_nonneg ((one_le_div hs).mpr hsR)
  have hi : IntervalIntegrable (fun y : ℝ => (Real.log (R/a))⁻¹/y) volume s R :=
    ContinuousOn.intervalIntegrable_of_Icc hsR
      (continuousOn_const.div continuousOn_id (fun y hy => (hs.trans_le hy.1).ne'))
  have he : Ioi s ∩ Ioc a R=Ioc s R := by
    ext y
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    constructor
    · rintro ⟨hy,hya,hyR⟩
      exact ⟨hy,hyR⟩
    · rintro ⟨hy,hyR⟩
      exact ⟨hy,has.trans_lt hy,hyR⟩
  unfold tailReciprocalLaw Revision20261203.compactTailPrior
  rw [measureReal_def,withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]
  have hnn : ∀ᵐ y ∂volume.restrict (Ioc s R), 0 ≤ (Real.log (R/a))⁻¹/y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact div_nonneg (inv_nonneg.mpr hJ.le) (hs.trans hy.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnn,
    ← intervalIntegral.integral_of_le hsR]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hs hR]
  have hnn' : 0 ≤ (Real.log (R*a⁻¹))⁻¹*Real.log (R/s) := by
    simpa only [div_eq_mul_inv] using mul_nonneg (inv_nonneg.mpr hJ.le) hlog
  rw [ENNReal.toReal_ofReal hnn']
  simp only [← div_eq_mul_inv]
  ring

theorem gaussian_unit_threshold_lower {u : ℝ} (hu : 0 ≤ u) :
    1-Real.exp (-u^2/2) ≤ (gaussianReal 0 1).real (Ici (-u)) := by
  have hh := Revision20261203.compact_gaussian_unit_left_tail (mean := 0) hu
  simp only [zero_sub] at hh
  have hm : (gaussianReal 0 1).real ((Ici (-u))ᶜ) ≤ (gaussianReal 0 1).real (Iic (-u)) :=
    measureReal_mono (μ := gaussianReal 0 1) (by intro x hx; simp only [compl_Ici,mem_Iio] at hx; exact hx.le)
  rw [measureReal_compl measurableSet_Ici,probReal_univ] at hm
  linarith

theorem scalarObservation_tail_lower {a R δ v : ℝ} (ha : 0 < a) (haR : a < R)
    (hδ : 0 < δ) (hv : 0 ≤ v) (ha2v : a ≤ 2*v) (hvR : 2*v ≤ R) :
    (Real.log (R/(2*v))/Real.log (R/a))*(1-Real.exp (-(v/Real.sqrt δ)^2/2)) ≤
      (scalarObservation (tailReciprocalLaw a R) δ).real (Ici v) := by
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hrect : Ioi (2*v) ×ˢ Ici (-(v/Real.sqrt δ)) ⊆
      (fun p : ℝ × ℝ => p.1+Real.sqrt δ*p.2) ⁻¹' Ici v := by
    intro p hp
    have hh := mul_le_mul_of_nonneg_left hp.2 hs.le
    rw [mul_neg,mul_div_cancel₀ _ hs.ne'] at hh
    change v ≤ p.1+Real.sqrt δ*p.2
    have hp1 : 2*v < p.1 := hp.1
    linarith
  unfold scalarObservation
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
  apply le_trans _ (measureReal_mono (μ := (tailReciprocalLaw a R).prod (gaussianReal 0 1)) hrect)
  rw [measureReal_prod_prod,tailReciprocalLaw_Ioi ha haR ha2v hvR]
  apply mul_le_mul_of_nonneg_left (gaussian_unit_threshold_lower (div_nonneg hv hs.le))
  exact div_nonneg (Real.log_nonneg ((one_le_div (ha.trans_le ha2v)).mpr hvR))
    (Real.log_pos ((one_lt_div ha).mpr haR)).le

end DiffusionLower.CurrentManuscript
