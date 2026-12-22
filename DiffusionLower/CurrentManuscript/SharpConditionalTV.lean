import DiffusionLower.Revision20261203.PreprocessingWrappedConditionalTVLedger

/-! Conditional recognition deducts the ordinary TV loss exactly once. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1200000

theorem conditional_recognition_single_tv {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    (ν : Measure H) [IsProbabilityMeasure ν] (P Q : H → Measure X)
    (hP : ∀p,IsProbabilityMeasure (P p)) (hQ : ∀p,IsProbabilityMeasure (Q p))
    (test : H → Set X) (hTest : ∀p,MeasurableSet (test p))
    (hOutMass : Measurable (fun p => Q p (test p)))
    (b : H → ℝ) (hb : Integrable b ν) {η α τ rate blind γ : ℝ} {q : ℝ≥0∞}
    (hSeen : (∫p,b p ∂ν)≤η) (hα : 0≤α) (hRate : 0<rate) (hblind : 0≤blind) (_hγ : 0≤γ)
    (hGap : γ≤α*(1-η)-τ-blind)
    (hTar : ∀ᵐp∂ν,α*(1-b p)≤(P p).real (test p))
    (hTV : Integrable (fun p => wrappedConditionalTV (P p) (Q p)) ν)
    (hAcc : (∫p,wrappedConditionalTV (P p) (Q p) ∂ν)≤τ)
    (hCharge : (∫⁻p,Q p (test p) ∂ν)≤6*ENNReal.ofReal rate*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (γ/(6*rate))≤q := by
  let mass := fun p => (Q p).real (test p)
  have hMassInt : Integrable mass ν := conditional_event_mass_integrable ν Q hQ test hOutMass
  have hRaw : ∀ᵐp∂ν,α*(1-b p)≤mass p+wrappedConditionalTV (P p) (Q p) := by
    filter_upwards [hTar] with p hp
    let _ : IsProbabilityMeasure (P p) := hP p
    let _ : IsProbabilityMeasure (Q p) := hQ p
    have hd := (le_abs_self _).trans
      (abs_measureReal_sub_le_totalVariationDistance (P p) (Q p) (test p) (hTest p))
    change (P p).real (test p)-mass p≤wrappedConditionalTV (P p) (Q p) at hd
    linarith
  have hInt := integral_mono_ae (((integrable_const 1).sub hb).const_mul α) (hMassInt.add hTV) hRaw
  rw [integral_const_mul] at hInt
  change α*(∫p,1-b p ∂ν)≤∫p,mass p+wrappedConditionalTV (P p) (Q p) ∂ν at hInt
  rw [integral_sub (integrable_const _) hb,integral_const,integral_add hMassInt hTV] at hInt
  simp only [probReal_univ,smul_eq_mul,one_mul] at hInt
  have hLower : γ+blind≤∫p,mass p ∂ν := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hSeen (1:ℝ)) hα
    linarith
  by_cases hq : q=∞
  · rw [hq]
    exact le_top
  have hFin : 6*ENNReal.ofReal rate*q+ENNReal.ofReal blind≠∞ := by finiteness
  have hUpper := ENNReal.toReal_mono hFin
    ((conditional_event_mass_lintegral ν Q hQ test hOutMass).trans_le hCharge)
  have hMI : 0≤∫p,mass p ∂ν := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  change (ENNReal.ofReal (∫p,mass p ∂ν)).toReal≤(6*ENNReal.ofReal rate*q+ENNReal.ofReal blind).toReal at hUpper
  rw [ENNReal.toReal_ofReal hMI,ENNReal.toReal_add
    (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hRate.le,ENNReal.toReal_ofReal hblind] at hUpper
  have hBound : γ/(6*rate)≤q.toReal := by
    apply (div_le_iff₀ (by positivity : 0<6*rate)).mpr
    linarith
  exact (ENNReal.ofReal_le_ofReal hBound).trans_eq (ENNReal.ofReal_toReal hq)

end DiffusionLower.CurrentManuscript
