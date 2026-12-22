import DiffusionLower.CurrentManuscript.TailLaw
import Mathlib.MeasureTheory.Measure.Support

/-! Exact closed-interval support, including the two endpoint points. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem support_restricted_interval {a R : ℝ} (haR : a < R) :
    (volume.restrict (Ioc a R)).support = Icc a R := by
  apply subset_antisymm
  · have hh := (Measure.support_restrict_subset (μ := (volume : Measure ℝ)) (s := Ioc a R)).trans
      inter_subset_left
    rwa [closure_Ioc haR.ne] at hh
  · rw [← closure_Ioo haR.ne]
    apply closure_minimal _ Measure.isClosed_support
    have hh := Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Ioc a R)
    simpa only [interior_Ioc, Measure.support_eq_univ, inter_univ] using hh

theorem support_tailCoreLaw {a R ell : ℝ} (haR : a < R) (hell : 0 < ell) :
    (tailCoreLaw a R ell).support = Icc a R := by
  have hZ := tailCoreNormalizer_pos haR hell
  have hm : Measurable (fun y => ENNReal.ofReal (tailCoreDensity a R ell y)) := by
    unfold tailCoreDensity
    fun_prop
  have hpos : ∀ᵐ y ∂volume.restrict (Ioc a R), ENNReal.ofReal (tailCoreDensity a R ell y) ≠ 0 := by
    filter_upwards [] with y
    exact (ENNReal.ofReal_pos.mpr (by unfold tailCoreDensity; positivity)).ne'
  have hrev := withDensity_absolutelyContinuous' hm.aemeasurable hpos
  apply subset_antisymm
  · rw [← support_restricted_interval haR]
    exact (withDensity_absolutelyContinuous _ _).support_mono
  · rw [← support_restricted_interval haR]
    exact hrev.support_mono

theorem support_tailReciprocalLaw {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    (tailReciprocalLaw a R).support = Icc a R := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal ((Real.log (R/a))⁻¹/y)) := by fun_prop
  have hpos : ∀ᵐ y ∂volume.restrict (Ioc a R), ENNReal.ofReal ((Real.log (R/a))⁻¹/y) ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (ENNReal.ofReal_pos.mpr (div_pos (inv_pos.mpr hJ) (ha.trans hy.1))).ne'
  have hrev := withDensity_absolutelyContinuous' hm.aemeasurable hpos
  apply subset_antisymm
  · rw [← support_restricted_interval haR]
    exact (withDensity_absolutelyContinuous _ _).support_mono
  · rw [← support_restricted_interval haR]
    exact hrev.support_mono

theorem support_currentTailScalarLaw {a R ell β w : ℝ}
    (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (_hw : 1 ≤ w) (hw' : w ≤ 2) :
    (currentTailScalarLaw a R ell β w).support = Icc a R := by
  apply subset_antisymm
  · exact Measure.support_subset_of_isClosed isClosed_Icc (currentTailScalarLaw_ae_mem a R ell β w)
  · rw [← support_tailCoreLaw haR hell]
    have hco : 0 < ENNReal.ofReal (1-w*β) := ENNReal.ofReal_pos.mpr (by nlinarith)
    have he : (ENNReal.ofReal (1-w*β) • tailCoreLaw a R ell).support =
        (tailCoreLaw a R ell).support := by
      rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]
      ext x
      change (∀ U : Set ℝ, x ∈ U → IsOpen U →
        0 < ENNReal.ofReal (1-w*β) * tailCoreLaw a R ell U) ↔ _
      simp only [ENNReal.mul_pos_iff, hco, true_and]
      rfl
    rw [← he]
    apply Measure.support_mono
    unfold currentTailScalarLaw
    exact Measure.le_add_right le_rfl

end DiffusionLower.CurrentManuscript
