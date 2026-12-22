import DiffusionLower.Revision20261203.PreprocessingLabeledInput
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedLaw

/-! Every coordinate of the actual retained iid experiment lies, almost
surely, in the original smooth marginal score class. The hypothesis
hRisk is the explicit two numerical error terms before their final
manuscript parameter calibration, not an oracle admissibility axiom. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem retained_iid_actual_labeled_input (c : I → Euc r)
    (hm : 0<m) (hM : 1≤M) {δ esc T β K E a b : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (hb : 0<β) (hb' : β≤1/2) (hT : 0<T)
    (ha : 0<a) (hK : 0<K) (hE : 0<E)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) (hD : ∀ i j, ‖c i-c j‖≤Real.sqrt r)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b))
    (hRisk : max (labeledEarlyUniformError m (Fintype.card I) a (Real.sqrt r) T E)
      (2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*T))*ENNReal.ofReal (β^2*Real.exp (-b*m/4))+
        2*ENNReal.ofReal (β^2*Real.exp (-b*m/4)))) ≤ ENNReal.ofReal (esc^2)) :
    let τ := retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
    ∀ᵐ books ∂Measure.pi (fun _ : I => τ), ∃ W : Input (r+m) (r+m) δ esc,
      W.prior=Cloud.dilate (Real.sqrt δ) (ambientLabeledDensePrior c books β) ∧
      W.field=Cloud.dilateField (Real.sqrt δ) (fixedGateDenseRawField c books T β K E) := by
  intro τ
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let _ : IsProbabilityMeasure τ := retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) hMass))
    (measure_ne_top _ _)
  have hb1 : β≤1 := by linarith
  have hRetain : MeasurableSet (denseBookRetentionEvent m M T β b) :=
    measurableSet_le (denseBookHighEnergy_measurable hm hb.le hb1 hT) measurable_const
  have h1 : ∀ᵐ C ∂τ, C∈denseBookRetentionEvent m M T β b :=
    retainedBookLaw_on_event _ hRetain
  have hJ : ∀ᵐ books ∂Measure.pi (fun _ : I => τ),
      ∀ i : I, books i∈denseBookRetentionEvent m M T β b := by
    apply Filter.eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : I => τ) (i:=i)).eventually h1
  filter_upwards [hJ] with books h
  have hKeep : ∀ i, denseBookHighEnergy T β (books i)≤ENNReal.ofReal (β^2*Real.exp (-b*m/4)) := h
  let W := actual_labeled_marginal_input c books hm hM hδ hδ1 hb.le hb' hT ha hK hE hc hD hSep hSmall
    ENNReal.ofReal_ne_top hKeep hRisk
  exact ⟨W,rfl,rfl⟩

end
end DiffusionLower.Revision20261203
