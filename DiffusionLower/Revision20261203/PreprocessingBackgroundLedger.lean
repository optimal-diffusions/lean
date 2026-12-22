import DiffusionLower.Revision20261203.PreprocessingModel
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The conditional-risk and cost ledger of (A.18). This module does not
yet assert the cloud's own pointwise visibility or private recognition. -/

open MeasureTheory Set SqrtDiffusion ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {X S Z : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]

/-- Keep the target fixed and average the TV distance **after** evaluating
the conditional fresh law at each realized `(D,S)`. -/
def conditionalTVRisk (N : ℕ) (P : Measure X) (A : PreprocessingKernels N X S Z)
    (target : Measure Z) [IsProbabilityMeasure target] : ℝ≥0∞ := by
  let _ : IsMarkovKernel A.fresh := A.fresh_probability
  exact conditionalRisk N P A (fun ds => ENNReal.ofReal (totalVariationDistance target (A.fresh ds)))

/-- For a fixed actual private event, restrict to the all-public data law
and charge at most `τ / p^N` in its event probability. The TV loss need not
be assumed measurable since only the measurable, one-event deficit is used. -/
theorem all_background_event_ledger (N : ℕ) (base hidden : Measure X)
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden] {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hp0 : p ≠ 0) (hq : q ≠ ∞) (A : PreprocessingKernels N X S Z)
    (target : Measure Z) [IsProbabilityMeasure target] {E : Set Z} (hE : MeasurableSet E)
    {τ : ℝ≥0∞} (hRisk : conditionalTVRisk N (p • base + q • hidden) A target ≤ τ) :
    target E ≤ conditionalRisk N base A (fun ds => A.fresh ds E) + τ/p^N := by
  let _ : IsMarkovKernel A.fresh := A.fresh_probability
  let _ : IsMarkovKernel A.save := A.save_probability
  let e : ((Fin N → X) × S) → ℝ≥0∞ := fun ds => A.fresh ds E
  let f : ((Fin N → X) × S) → ℝ≥0∞ := fun ds => target E - e ds
  have hEm : Measurable e := Kernel.measurable_coe A.fresh hE
  have hFm : Measurable f := measurable_const.sub hEm
  have hF (ds : (Fin N → X) × S) : f ds ≤ ENNReal.ofReal (totalVariationDistance target (A.fresh ds)) := by
    have H := abs_measureReal_sub_le_totalVariationDistance target (A.fresh ds) E hE
    rw [measureReal_def,measureReal_def] at H
    have h := (le_abs_self ((target E).toReal-(e ds).toReal)).trans H
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top target E),
      ENNReal.ofReal_toReal (measure_ne_top (A.fresh ds) E)] at h'
    exact h'
  have hpF : p^N * conditionalRisk N base A f ≤ τ :=
    (all_background_expected_risk N base hidden hp hq A f hFm).trans
      ((lintegral_mono hF).trans hRisk)
  have hRatio : conditionalRisk N base A f ≤ τ/p^N :=
    (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hp0))
      (Or.inl (ENNReal.pow_ne_top hp))).2 (by simpa only [mul_comm] using hpF)
  have hSum : target E ≤ conditionalRisk N base A e + conditionalRisk N base A f := by
    unfold conditionalRisk
    rw [← lintegral_add_left hEm]
    calc
      target E = ∫⁻ _ : (Fin N → X) × S, target E ∂((trainingLaw N base).compProd A.save) := by
        rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := lintegral_mono (fun ds => le_add_tsub)
  exact hSum.trans (add_le_add_right hRatio _)

/-- Scalar inversion of (A.18). Here `unseen` is the mass of the private
event, `visibility/bins` is the per-query reference hit cost, and `blind`
is the reference's output-only chance of guessing the event. -/
theorem all_background_query_bound {unseen τ p bins visibility blind budget : ℝ} {N : ℕ}
    (hBins : 0 ≤ bins) (hVis : 0 < visibility) (hBudget : 0 ≤ budget)
    (hLedger : unseen ≤ visibility*budget/bins + blind + τ/p^N) :
    bins/visibility * max (unseen - τ/p^N - blind) 0 ≤ budget := by
  by_cases hBins0 : bins = 0
  · simp [hBins0,hBudget]
  have hBins' : 0 < bins := lt_of_le_of_ne hBins (Ne.symm hBins0)
  have hRate : unseen-τ/p^N-blind ≤ visibility*budget/bins := by linarith
  have hPos : 0 ≤ visibility*budget/bins := by positivity
  apply (mul_le_mul_of_nonneg_left (max_le hRate hPos) (by positivity)).trans
  have F : bins/visibility*(visibility*budget/bins)=budget := by field_simp
  rw [F]

end
end DiffusionLower.Revision20261203
