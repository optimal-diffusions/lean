import DiffusionLower.Revision20261203.PreprocessingExactCap
import DiffusionLower.Model.PositiveQueries

/-! Suppressing every fresh query changes conditional TV by at most the
actual expected fresh count, including infinite-cost executions. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactFresh
open DiffusionLower DiffusionLower.Revision20261203
variable {D Λ Q R O : Type*} [MeasurableSpace D] [MeasurableSpace Λ]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

def suppress (A : Algorithm (D × Λ) Q R O) (fallback : O) (p : D × Λ) : O :=
  if A.stop 0 p Fin.elim0 then A.out 0 p Fin.elim0 else fallback

theorem measurable_suppress (A : Algorithm (D × Λ) Q R O) (fallback : O) : Measurable (suppress A fallback) := by
  have h : Measurable (fun p : D × Λ => (p,(Fin.elim0 : Fin 0 → R))) :=
    measurable_id.prodMk measurable_const
  exact Measurable.ite (measurableSet_eq.preimage ((A.measurable_stop 0).comp h))
    ((A.measurable_out 0).comp h) measurable_const

theorem suppress_agrees (A : Algorithm (D × Λ) Q R O) (fallback : O) (f : Q → R)
    (p : D × Λ) (hc : A.queryCount f p < 1) : suppress A fallback p = A.result f p := by
  classical
  have h0 : A.stopped f p 0 = true := by
    by_contra! h
    have hn : A.stopped f p 0=false := Bool.eq_false_of_not_eq_true h
    have ha : A.Active f p 0 := fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ hn
    have hone : (1:ℝ≥0∞) ≤ A.queryCount f p := by
      have H := ENNReal.le_tsum (f:=fun i => if A.Active f p i then (1:ℝ≥0∞) else 0) 0
      simpa only [Algorithm.queryCount,ite_eq_left ha] using H
    exact (not_lt_of_ge hone) hc
  have hh : A.Halts f p := ⟨0,h0⟩
  have ht : A.haltTime f p = 0 := by
    rw [Algorithm.haltTime,dite_eq_left hh]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hh h0)
  unfold suppress
  change A.stop 0 p Fin.elim0 = true at h0
  rw [h0]
  change A.out 0 p Fin.elim0 = A.out (A.haltTime f p) p (A.transcript f p (A.haltTime f p))
  rw [ht,Algorithm.transcript_zero]

theorem conditional_TV_debit (ν : Measure D) [IsProbabilityMeasure ν]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (target : Measure O) [IsProbabilityMeasure target]
    (A : Algorithm (D × Λ) Q R O) (fallback : O) (f : Q → R) (hf : Measurable f)
    {q τ : ℝ≥0∞} (hCost : (∫⁻ p, A.queryCount f p ∂ν.prod μ) ≤ q)
    (hRisk : let actual : Kernel D O := (Kernel.id ×ₖ Kernel.const D μ).map (A.result f)
      let _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const D μ) (A.measurable_result' hf)
      (∫⁻ d, ENNReal.ofReal (totalVariationDistance target (actual d)) ∂ν) ≤ τ) :
    let zero : Kernel D O := (Kernel.id ×ₖ Kernel.const D μ).map (suppress A fallback)
    let _ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const D μ) (measurable_suppress A fallback)
    (∫⁻ d, ENNReal.ofReal (totalVariationDistance target (zero d)) ∂ν) ≤ τ+q := by
  classical
  have hcMeas : Measurable (A.queryCount f) := by
    apply Measurable.tsum
    intro i
    exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const
  have h := capped_preprocessing_conditional_tv ν μ target (A.result f) (suppress A fallback)
    (A.measurable_result' hf) (measurable_suppress A fallback) (fun _ => 0) measurable_const
    (A.queryCount f) hcMeas (J:=1) (P:=0)
    one_ne_zero ENNReal.one_ne_top (by simp) hCost
    (fun d w _ hc => (suppress_agrees A fallback f (d,w) hc).symm) hRisk
  simpa only [ENNReal.zero_div,add_zero] using h

theorem fresh_eighth_of_zero_floor {q : ℝ≥0∞}
    (h : ENNReal.ofReal ((5:ℝ)/8) ≤ ENNReal.ofReal ((49:ℝ)/100)+q) :
    ENNReal.ofReal ((1:ℝ)/8) ≤ q := by
  by_cases hq : q=∞
  · simp [hq]
  · have ht : ENNReal.ofReal ((49:ℝ)/100)+q ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hq⟩
    have hr := ENNReal.toReal_mono ht h
    rw [ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_add ENNReal.ofReal_ne_top hq,
      ENNReal.toReal_ofReal (by norm_num)] at hr
    exact (ENNReal.ofReal_le_iff_le_toReal hq).2 (by linarith)

end SqrtDiffusion.CurrentMatching.ExactFresh
