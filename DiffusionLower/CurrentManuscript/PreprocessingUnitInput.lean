import DiffusionLower.CurrentManuscript.PreprocessingDenseLocalEnergy
import DiffusionLower.Revision20261203.PreprocessingLabeledInput

/-! Actual current unit-variance inputs for the routed labeled preprocessing family. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

set_option maxHeartbeats 2200000

theorem current_labeled_raw_score_risk (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {esc T β K E a : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hT : 1≤T) (ha : 32≤a) (hK : 0<K) (hE : 0<E)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) (hD : ∀ i j, ‖c i-c j‖≤Real.sqrt r)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    {H : ℝ≥0∞} (hH : H≠⊤) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤H)
    (hLocal : ∀ i t, 0<t → ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖Dense.Revised.oracle (books i) β K E t x-exactScore (Dense.Revised.prior (books i) β) t x‖^2)
      ∂smoothed (Dense.Revised.prior (books i) β) t) ≤ ENNReal.ofReal (17*E))
    (hRisk : max (9*labeledEarlyUniformError m (Fintype.card I) a (Real.sqrt r) T E)
      (2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*T))*H+2*H)) ≤ ENNReal.ofReal (esc^2)) :
    ∀ t, 0<t → ENNReal.ofReal t*(∫⁻ y, ENNReal.ofReal
      (‖fixedGateDenseRawField c books T β K E t y-exactScore (ambientLabeledDensePrior c books β) t y‖^2)
      ∂smoothed (ambientLabeledDensePrior c books β) t) ≤ ENNReal.ofReal (esc^2) := by
  intro t ht
  have hT0 : 0<T := by linarith
  have hh (y : Euc (r+m)) : fixedGateDenseRawField c books T β K E t y=
      actualLabeledDenseField books c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) t y :=
    actualLabeledDenseBorel_eq_at hm books c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) ht y
  simp_rw [hh]
  exact (current_labeled_all_variance_score_bound hm hM books c hb hb' hK hE hT ha
    (Real.sqrt_nonneg r) (by positivity) hc hD hSep hSmall concreteLabeledSpatialGate
    (concreteLabeledTimeGate T) concreteLabeledSpatialGate_smooth.continuous.measurable
    (concreteLabeledTimeGate_smooth T).continuous.measurable (fun _ => concreteLabeledSpatialGate_zero)
    (fun _ => concreteLabeledSpatialGate_one) concreteLabeledSpatialGate_unit
    (concreteLabeledTimeGate_unit T) (fun _ => concreteLabeledTimeGate_one hT0)
    (fun _ => concreteLabeledTimeGate_zero hT0) hH hKeep hLocal ht).trans hRisk

def current_labeled_unit_input (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {esc T β K E a : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hT : 1≤T) (ha : 32≤a) (hK : 0<K) (hE : 0<E)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) (hD : ∀ i j, ‖c i-c j‖≤Real.sqrt r)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    {H : ℝ≥0∞} (hH : H≠⊤) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤H)
    (hLocal : ∀ i t, 0<t → ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖Dense.Revised.oracle (books i) β K E t x-exactScore (Dense.Revised.prior (books i) β) t x‖^2)
      ∂smoothed (Dense.Revised.prior (books i) β) t) ≤ ENNReal.ofReal (17*E))
    (hRisk : max (9*labeledEarlyUniformError m (Fintype.card I) a (Real.sqrt r) T E)
      (2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*T))*H+2*H)) ≤ ENNReal.ofReal (esc^2)) :
    Input (r+m) ((r+m:ℕ):ℝ) 1 esc := by
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) := ambientLabeledPrior_probability c
    (fun i => Dense.Revised.prior (books i) β)
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb (by linarith))
  exact boundedL2Input (by omega) (ambientLabeledDensePrior c books β) (fixedGateDenseRawField c books T β K E)
    (actual_labeled_dense_full_radius c books hm hM hb (by linarith) hc)
    (actualLabeledDenseBorel_measurable hm hM books c T hb hb' K E _ _
      concreteLabeledSpatialGate_smooth.continuous.measurable
      (concreteLabeledTimeGate_smooth T).continuous.measurable)
    (current_labeled_raw_score_risk c books hm hM hb hb' hT ha hK hE hc hD hSep hSmall hH hKeep hLocal hRisk)

end DiffusionLower.CurrentManuscript
