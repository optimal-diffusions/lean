import DiffusionLower.Revision20261203.PreprocessingRecognitionMetrics
import DiffusionLower.Revision20261203.PreprocessingExposureBudget

/-! A.e.-good-book conditional TV ledger. The actual target need not have
a measurable private-test mass separately if the pointwise target mass
certificate supplies a measurable lower envelope. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1100000

def wrappedConditionalTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ :=
  sSup {r : ℝ | ∃ B : Set X, MeasurableSet B ∧ r=|P.real B-Q.real B|}

theorem wrappedConditionalTV_eq {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    wrappedConditionalTV P Q=totalVariationDistance P Q := rfl

theorem wrapped_conditional_recognition_ae_TV {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    (ν : Measure H) [IsProbabilityMeasure ν] (P Q : H → Measure X)
    (hP : ∀ p, IsProbabilityMeasure (P p)) (hQ : ∀ p, IsProbabilityMeasure (Q p))
    (test : H → Set X) (hTest : ∀ p, MeasurableSet (test p))
    (hOutMass : Measurable (fun p => Q p (test p)))
    (b : H → ℝ) (hb : Integrable b ν) (hSeen : (∫ p,b p ∂ν)≤1/4)
    {α τ rate blind : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<rate) (hblind : 0≤blind) (hbα : blind≤α/8) (hτα : τ≤α/4)
    (hTar : ∀ᵐ p ∂ν, α*(1-b p)≤(P p).real (test p))
    (hTV : Integrable (fun p => wrappedConditionalTV (P p) (Q p)) ν)
    (hAcc : (∫ p, wrappedConditionalTV (P p) (Q p) ∂ν)≤τ)
    (hCharge : (∫⁻ p, Q p (test p) ∂ν)≤6*ENNReal.ofReal rate*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*rate))≤q := by
  let TV := fun p => wrappedConditionalTV (P p) (Q p)
  let mass := fun p => (Q p).real (test p)
  have hMassInt : Integrable mass ν := conditional_event_mass_integrable ν Q hQ test hOutMass
  have hRaw : ∀ᵐ p ∂ν, α*(1-b p)≤mass p+TV p := by
    filter_upwards [hTar] with p hp
    let _ : IsProbabilityMeasure (P p) := hP p
    let _ : IsProbabilityMeasure (Q p) := hQ p
    have hDist := (le_abs_self _).trans
      (abs_measureReal_sub_le_totalVariationDistance (P p) (Q p) (test p) (hTest p))
    change (P p).real (test p)-mass p≤TV p at hDist
    linarith only [hp,hDist]
  have hInt := integral_mono_ae ((integrable_const 1).sub hb |>.const_mul α)
    (hMassInt.add hTV) hRaw
  rw [integral_const_mul] at hInt
  change α*(∫ p, 1-b p ∂ν)≤∫ p,mass p+TV p ∂ν at hInt
  rw [integral_sub (integrable_const _) hb,integral_const,integral_add hMassInt hTV] at hInt
  simp only [probReal_univ,smul_eq_mul,one_mul] at hInt
  have hLower : α/4≤∫ p, mass p ∂ν := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hSeen (1:ℝ)) hα
    linarith only [hInt,hh,hAcc,hτα,hα]
  have hUpper := conditional_event_mass_lintegral ν Q hQ test hOutMass
  exact paid_fresh_count_from_recognition hα hρ hblind hbα _ hLower (hUpper.trans_le hCharge)

end
end DiffusionLower.Revision20261203
