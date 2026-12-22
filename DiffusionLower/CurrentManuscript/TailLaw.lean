import DiffusionLower.Revision20261203.CompactHeatLaws
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The literal truncated-exponential core and reciprocal-density tail.
All scalar coordinates here are physical coordinates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace DiffusionLower.CurrentManuscript

def tailCoreNormalizer (a R ell : ℝ) : ℝ :=
  ell*(1-Real.exp (-(R-a)/ell))

def tailCoreDensity (a R ell y : ℝ) : ℝ :=
  Real.exp (-(y-a)/ell) / tailCoreNormalizer a R ell

def tailCoreLaw (a R ell : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a R)).withDensity
    (fun y => ENNReal.ofReal (tailCoreDensity a R ell y))

def tailReciprocalLaw (a R : ℝ) : Measure ℝ :=
  Revision20261203.compactTailPrior a R (Real.log (R/a))⁻¹

def currentTailScalarLaw (a R ell β w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-w*β) • tailCoreLaw a R ell +
    ENNReal.ofReal (w*β) • tailReciprocalLaw a R

theorem tailCoreNormalizer_pos {a R ell : ℝ} (haR : a < R) (hell : 0 < ell) :
    0 < tailCoreNormalizer a R ell := by
  have hh : 0 < (R-a)/ell := div_pos (sub_pos.mpr haR) hell
  have he : Real.exp (-(R-a)/ell) < 1 := by
    rw [neg_div]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos hell (sub_pos.mpr he)

theorem integral_tail_core_weight {a R ell : ℝ} (hell : 0 < ell) :
    (∫ y in a..R, Real.exp (-(y-a)/ell)) = tailCoreNormalizer a R ell := by
  have hderiv (y : ℝ) : HasDerivAt (fun z => -ell*Real.exp (-(z-a)/ell))
      (Real.exp (-(y-a)/ell)) y := by
    have hh := ((((hasDerivAt_id y).sub_const a).neg.div_const ell).exp).const_mul (-ell)
    convert hh using 1 <;> dsimp only [Pi.neg_apply, id_eq]
    field_simp
  have hi : IntervalIntegrable (fun y => Real.exp (-(y-a)/ell)) volume a R :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-(y-a)/ell))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) hi]
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, tailCoreNormalizer]
  ring

theorem tailCoreLaw_integral {a R ell : ℝ} (haR : a < R) (hell : 0 < ell)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (tailCoreLaw a R ell) ∧
      (∫ y, f y ∂tailCoreLaw a R ell) =
        ∫ y in a..R, tailCoreDensity a R ell y * f y := by
  have hZ := tailCoreNormalizer_pos haR hell
  have hd : Continuous (tailCoreDensity a R ell) := by unfold tailCoreDensity; fun_prop
  have hI : IntervalIntegrable (fun y => tailCoreDensity a R ell y*f y) volume a R :=
    (hd.mul hf).intervalIntegrable a R
  have hm : Measurable (fun y => ENNReal.ofReal (tailCoreDensity a R ell y)) := hd.measurable.ennreal_ofReal
  have he : (fun y => (ENNReal.ofReal (tailCoreDensity a R ell y)).toReal • f y) =
      fun y => tailCoreDensity a R ell y * f y := by
    funext y
    rw [ENNReal.toReal_ofReal (by unfold tailCoreDensity; positivity), smul_eq_mul]
  have hi : Integrable (fun y => (ENNReal.ofReal (tailCoreDensity a R ell y)).toReal • f y)
      (volume.restrict (Ioc a R)) := by
    rw [he]
    exact hI.1
  refine ⟨(integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr hi, ?_⟩
  unfold tailCoreLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), he,
    intervalIntegral.integral_of_le haR.le]

theorem isProbabilityMeasure_tailCoreLaw {a R ell : ℝ} (haR : a < R) (hell : 0 < ell) :
    IsProbabilityMeasure (tailCoreLaw a R ell) := by
  have hZ := tailCoreNormalizer_pos haR hell
  have hh := (tailCoreLaw_integral haR hell (continuous_const (y := (1:ℝ)))).2
  simp only [mul_one, tailCoreDensity] at hh
  rw [intervalIntegral.integral_div, integral_tail_core_weight hell, div_self hZ.ne',
    integral_const, smul_eq_mul, mul_one] at hh
  have hfin : tailCoreLaw a R ell univ ≠ ∞ := by
    intro htop
    rw [Measure.real, htop, ENNReal.toReal_top] at hh
    norm_num at hh
  constructor
  exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp (by
    simpa only [Measure.real, ENNReal.toReal_one] using hh)

theorem isProbabilityMeasure_tailReciprocalLaw {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    IsProbabilityMeasure (tailReciprocalLaw a R) := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hp := Revision20261203.compact_prior_probability ha haR.le
    (inv_nonneg.mpr hJ.le) (show (0:ℝ) ≤ 0 by rfl) (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ)+1*((Real.log (R/a))⁻¹*Real.log (R/a)) = 1 by field_simp; ring)
  simpa only [Revision20261203.compactPrior, ENNReal.ofReal_zero, zero_smul,
    zero_add, ENNReal.ofReal_one, one_smul, tailReciprocalLaw] using hp

theorem isProbabilityMeasure_currentTailScalarLaw {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsProbabilityMeasure (currentTailScalarLaw a R ell β w) := by
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  have hwb : 0 ≤ w*β := mul_nonneg (by linarith) hβ
  have hwble : w*β ≤ 1 := by nlinarith
  constructor
  simp only [currentTailScalarLaw, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 1-w*β) hwb]
  norm_num

theorem currentTailScalarLaw_integral {a R ell β w : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (currentTailScalarLaw a R ell β w) ∧
      (∫ y, f y ∂currentTailScalarLaw a R ell β w) =
        (1-w*β)*(∫ y in a..R, tailCoreDensity a R ell y*f y) +
          (w*β/Real.log (R/a))*(∫ y in a..R, f y/y) := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  obtain ⟨hiC, hC⟩ := tailCoreLaw_integral haR hell hf
  obtain ⟨hiT, hT⟩ := Revision20261203.compact_tail_prior_integral ha haR.le
    (inv_nonneg.mpr hJ.le) hf
  have hi₁ := hiC.smul_measure (ENNReal.ofReal_ne_top (r := 1-w*β))
  have hi₂ := hiT.smul_measure (ENNReal.ofReal_ne_top (r := w*β))
  refine ⟨hi₁.add_measure hi₂, ?_⟩
  have hwb : 0 ≤ w*β := mul_nonneg (by linarith) hβ
  have hwble : w*β ≤ 1 := by nlinarith
  unfold currentTailScalarLaw tailReciprocalLaw
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-w*β), ENNReal.toReal_ofReal hwb,
    smul_eq_mul, smul_eq_mul, hC, hT]
  ring

theorem tailCoreLaw_ae_mem (a R ell : ℝ) :
    ∀ᵐ y ∂tailCoreLaw a R ell, y ∈ Icc a R := by
  have hbase : ∀ᵐ y ∂volume.restrict (Ioc a R), y ∈ Ioc a R :=
    ae_restrict_mem measurableSet_Ioc
  have hcore : ∀ᵐ y ∂tailCoreLaw a R ell, y ∈ Ioc a R :=
    hbase.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  exact hcore.mono fun _ h => ⟨h.1.le, h.2⟩

theorem tailReciprocalLaw_ae_mem (a R : ℝ) :
    ∀ᵐ y ∂tailReciprocalLaw a R, y ∈ Icc a R := by
  have hbase : ∀ᵐ y ∂volume.restrict (Ioc a R), y ∈ Ioc a R :=
    ae_restrict_mem measurableSet_Ioc
  have htail : ∀ᵐ y ∂tailReciprocalLaw a R, y ∈ Ioc a R :=
    hbase.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  exact htail.mono fun _ h => ⟨h.1.le, h.2⟩

theorem currentTailScalarLaw_ae_mem (a R ell β w : ℝ) :
    ∀ᵐ y ∂currentTailScalarLaw a R ell β w, y ∈ Icc a R := by
  exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (tailCoreLaw_ae_mem a R ell) _,
    Measure.ae_smul_measure (tailReciprocalLaw_ae_mem a R) _⟩

end DiffusionLower.CurrentManuscript
