import DiffusionLower.CurrentManuscript.TailCoreEvent
import DiffusionLower.CurrentManuscript.TailReciprocalEvent

/-! Literal terminal halfspaces and their unchanged core/tail mixture weights. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem scalarObservation_mixture {a R ell β w δ : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) :
    scalarObservation (currentTailScalarLaw a R ell β w) δ=
      ENNReal.ofReal (1-w*β) • scalarObservation (tailCoreLaw a R ell) δ+
        ENNReal.ofReal (w*β) • scalarObservation (tailReciprocalLaw a R) δ := by
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  let : IsFiniteMeasure (ENNReal.ofReal (w*β) • tailReciprocalLaw a R) :=
    Measure.smul_finite _ (by simp)
  unfold scalarObservation currentTailScalarLaw
  rw [Measure.add_prod,Measure.map_add _ _ (by fun_prop),Measure.prod_smul_left,
    Measure.prod_smul_left,Measure.map_smul _ (by fun_prop),Measure.map_smul _ (by fun_prop)]

theorem scalarObservation_mixture_real {a R ell β w δ : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (E : Set ℝ) :
    (scalarObservation (currentTailScalarLaw a R ell β w) δ).real E=
      (1-w*β)*(scalarObservation (tailCoreLaw a R ell) δ).real E+
        w*β*(scalarObservation (tailReciprocalLaw a R) δ).real E := by
  let := isProbabilityMeasure_tailCoreLaw haR hell
  let := isProbabilityMeasure_tailReciprocalLaw ha haR
  let := isProbabilityMeasure_scalarObservation (tailCoreLaw a R ell) δ
  let := isProbabilityMeasure_scalarObservation (tailReciprocalLaw a R) δ
  have hwβ : 0 ≤ w*β := mul_nonneg (by linarith) hβ
  have hwβ' : 0 ≤ 1-w*β := by nlinarith
  let : IsFiniteMeasure (ENNReal.ofReal (1-w*β) • scalarObservation (tailCoreLaw a R ell) δ) :=
    Measure.smul_finite _ (by simp)
  let : IsFiniteMeasure (ENNReal.ofReal (w*β) • scalarObservation (tailReciprocalLaw a R) δ) :=
    Measure.smul_finite _ (by simp)
  rw [scalarObservation_mixture ha haR hell,measureReal_add_apply,
    measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hwβ',ENNReal.toReal_ofReal hwβ]

def tailHalfspace {d : ℕ} (hd : 1 ≤ d) (v : ℝ) : Set (Euc d) :=
  (fun x => x (Fin.castLE hd 0)) ⁻¹' Ici v

theorem measurableSet_tailHalfspace {d : ℕ} (hd : 1 ≤ d) (v : ℝ) : MeasurableSet (tailHalfspace hd v) :=
  (by fun_prop : Measurable (fun x : Euc d => x (Fin.castLE hd 0))) measurableSet_Ici

theorem currentTailPrior_target_event {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (v : ℝ) :
    (smoothed (currentTailPrior hd δ R β w) δ).real (tailHalfspace hd v)=
      (1-w*β)*(scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v)+
        w*β*(scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v) := by
  have hh := congrArg (fun μ : Measure ℝ => μ.real (Ici v))
    (currentTailPrior_target_observation hd hδ haR hβ hβ' hw hw')
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at hh
  exact hh.trans (scalarObservation_mixture_real (by positivity) haR (by positivity) hβ hβ' hw hw' _)

theorem current_tail_event_gap {d : ℕ} (hd : 1 ≤ d) {δ R β h v : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hBg : (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v) ≤ β^2)
    (hTail : (1:ℝ)/4 ≤ (scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v)) :
    let p := (smoothed (currentTailPrior hd δ R β 1) δ).real (tailHalfspace hd v)
    let q := (smoothed (currentTailPrior hd δ R β (1+h)) δ).real (tailHalfspace hd v)
    q ≤ 3*β ∧ h*β/8 ≤ q-p := by
  dsimp only
  let bg := (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v)
  let z := (scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v)
  let := isProbabilityMeasure_tailReciprocalLaw (a := Real.sqrt δ/4) (by positivity) haR
  let := isProbabilityMeasure_scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ
  have hz1 : z ≤ 1 := measureReal_le_one
  have hbg0 : 0 ≤ bg := measureReal_nonneg
  have hb2 : β^2 ≤ β := by nlinarith
  have hgap : (1:ℝ)/8 ≤ z-bg := by nlinarith [sq_nonneg (β-1/4)]
  rw [currentTailPrior_target_event hd hδ haR hβ.le hβ' (show 1 ≤ 1+h by linarith) (show 1+h ≤ 2 by linarith),
    currentTailPrior_target_event hd hδ haR hβ.le hβ' (by norm_num : (1:ℝ) ≤ 1) (by norm_num)]
  change (1-(1+h)*β)*bg+(1+h)*β*z ≤ 3*β ∧
    h*β/8 ≤ ((1-(1+h)*β)*bg+(1+h)*β*z)-((1-1*β)*bg+1*β*z)
  constructor
  · have h0 : 0 ≤ (1+h)*β := by positivity
    have h1 : (1+h)*β ≤ 2*β := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hz1 h0
    nlinarith [mul_nonneg h0 hbg0]
  · have hp := mul_le_mul_of_nonneg_left hgap (mul_nonneg hh hβ.le)
    nlinarith [hp]

end DiffusionLower.CurrentManuscript
