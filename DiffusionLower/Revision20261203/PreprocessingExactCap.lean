import SqrtDiffusion.Probability.TotalVariation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Keep the conditioned-on-data/state TV loss when replacing capped
preprocessing and suppressing fresh queries. The paid penalty is `P/J+q`. -/

open MeasureTheory Set SqrtDiffusion ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

private theorem tv_congr_laws {X : Type*} [MeasurableSpace X]
    (P Q P' Q' : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hP : P=P') (hQ : Q=Q') :
    totalVariationDistance P Q = totalVariationDistance P' Q' := by
  subst P'
  subst Q'
  rfl

theorem tv_of_same_seed_disagreement {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → O) (hf : Measurable f) (hg : Measurable g)
    {B : Set Ω} (hEq : ∀ z ∉ B, f z=g z) :
    let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    let _ : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    totalVariationDistance (μ.map f) (μ.map g) ≤ μ.real B := by
  intro _ _
  apply totalVariationDistance_le_of_forall
  intro E hE
  rw [measureReal_def,measureReal_def,Measure.map_apply hf hE,Measure.map_apply hg hE,
    ← measureReal_def,← measureReal_def]
  have h1 : f ⁻¹' E ⊆ (g ⁻¹' E) ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    · exact Or.inl (show g z ∈ E from (hEq z h) ▸ hz)
  have h2 : g ⁻¹' E ⊆ (f ⁻¹' E) ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inr h
    · exact Or.inl (show f z ∈ E from (hEq z h).symm ▸ hz)
  have hL := (measureReal_mono (μ:=μ) h1).trans (measureReal_union_le _ _)
  have hR := (measureReal_mono (μ:=μ) h2).trans (measureReal_union_le _ _)
  exact abs_le.2 ⟨by linarith,by linarith⟩

theorem count_event_le_expected {D : Type*} [MeasurableSpace D]
    (μ : Measure D) (cost : D → ℝ≥0∞) (hM : Measurable cost) {s q : ℝ≥0∞}
    (hs : s ≠ 0) (hs' : s ≠ ∞) (hq : (∫⁻ x, cost x ∂μ) ≤ q) :
    μ {x | s ≤ cost x} ≤ q/s := by
  let E : Set D := {x | s ≤ cost x}
  have hE : MeasurableSet E := measurableSet_le measurable_const hM
  have hh : s*μ E ≤ ∫⁻ x, cost x ∂μ := by
    rw [← setLIntegral_const,← lintegral_indicator hE]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      exact h
    · simp [h]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hs) (Or.inl hs')).2
    (by simpa only [mul_comm] using hh.trans hq)

/-- The bound on expected conditional loss, not a loss of the averaged
output. The true and capped output functions use the same independent
fresh seed. The capped output may differ only if offline or fresh
query requests cross their specified triggers. -/
theorem capped_preprocessing_conditional_tv
    {D Ω O : Type*} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace O]
    (ν : Measure D) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (target : Measure O) [IsProbabilityMeasure target]
    (f g : D × Ω → O) (hf : Measurable f) (hg : Measurable g)
    (offline : D → ℝ≥0∞) (hoffline : Measurable offline)
    (fresh : D × Ω → ℝ≥0∞) (hfresh : Measurable fresh)
    {J P q τ : ℝ≥0∞} (hJ0 : J ≠ 0) (hJ1 : J ≠ ∞)
    (hP : (∫⁻ s, offline s ∂ν) ≤ P) (hq : (∫⁻ s, fresh s ∂ν.prod μ) ≤ q)
    (hAgree : ∀ s ω, offline s < J → fresh (s,ω) < 1 → f (s,ω)=g (s,ω)) :
    let original := (Kernel.id ×ₖ Kernel.const D μ).map f
    let capped := (Kernel.id ×ₖ Kernel.const D μ).map g
    let _ : IsMarkovKernel original := Kernel.IsMarkovKernel.map _ hf
    let _ : IsMarkovKernel capped := Kernel.IsMarkovKernel.map _ hg
    (∫⁻ s, ENNReal.ofReal (totalVariationDistance target (original s)) ∂ν) ≤ τ →
    (∫⁻ s, ENNReal.ofReal (totalVariationDistance target (capped s)) ∂ν) ≤ τ+P/J+q := by
  intro original capped hOrigMark hCapMark hRisk
  let BO : Set D := {s | J ≤ offline s}
  let BF : Set (D × Ω) := {s | 1 ≤ fresh s}
  let E : D → Set Ω := fun s => {ω | s ∈ BO ∨ (s,ω) ∈ BF}
  have hBO : MeasurableSet BO := measurableSet_le measurable_const hoffline
  have hBF : MeasurableSet BF := measurableSet_le measurable_const hfresh
  have hE : MeasurableSet {s : D × Ω | s.2 ∈ E s.1} := (hBO.preimage measurable_fst).union hBF
  have hEm : Measurable (fun s => μ (E s)) := by
    let k := Kernel.const D μ
    have H := Kernel.measurable_kernel_prodMk_left (κ:=k) hE
    have hForm (s : D) : Prod.mk s ⁻¹' {z : D × Ω | z.2 ∈ E z.1} = E s := rfl
    simpa only [k,Kernel.const_apply,hForm] using H
  have hCap s : totalVariationDistance (original s) (capped s) ≤ μ.real (E s) := by
    have hf' : Measurable (fun ω : Ω => f (s,ω)) := hf.comp measurable_prodMk_left
    have hg' : Measurable (fun ω : Ω => g (s,ω)) := hg.comp measurable_prodMk_left
    have h1 : original s = μ.map (fun ω : Ω => f (s,ω)) := by
      rw [Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
        Measure.dirac_prod,Measure.map_map hf measurable_prodMk_left]
      rfl
    have h2 : capped s = μ.map (fun ω : Ω => g (s,ω)) := by
      rw [Kernel.map_apply _ hg,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
        Measure.dirac_prod,Measure.map_map hg measurable_prodMk_left]
      rfl
    have h := tv_of_same_seed_disagreement μ _ _ hf' hg' (B:=E s) (fun ω hw => by
      have hh := not_or.mp hw
      exact hAgree s ω (lt_of_not_ge hh.1) (lt_of_not_ge hh.2))
    let _ : IsProbabilityMeasure (μ.map (fun ω : Ω => f (s,ω))) :=
      (Measure.isProbabilityMeasure_map_iff hf'.aemeasurable).2 inferInstance
    let _ : IsProbabilityMeasure (μ.map (fun ω : Ω => g (s,ω))) :=
      (Measure.isProbabilityMeasure_map_iff hg'.aemeasurable).2 inferInstance
    exact (tv_congr_laws _ _ _ _ h1 h2).le.trans h
  have hStep s : ENNReal.ofReal (totalVariationDistance target (capped s)) ≤
      ENNReal.ofReal (totalVariationDistance target (original s)) + μ (E s) := by
    have H := (totalVariationDistance_triangle target (original s) (capped s)).trans
      (add_le_add_right (hCap s) _)
    convert ENNReal.ofReal_le_ofReal H using 1
    rw [ENNReal.ofReal_add (totalVariationDistance_nonneg _ _) measureReal_nonneg,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hBadge : (∫⁻ s, μ (E s) ∂ν) ≤ P/J+q := by
    change (∫⁻ s, μ (Prod.mk s ⁻¹' {z : D × Ω | z.2 ∈ E z.1}) ∂ν) ≤ P/J+q
    rw [← Measure.prod_apply hE]
    apply (measure_union_le _ _).trans
    have hProd : (ν.prod μ) (Prod.fst ⁻¹' BO) = ν BO := by
      rw [← Measure.map_apply measurable_fst hBO,Measure.map_fst_prod]
      simp
    change (ν.prod μ) (Prod.fst ⁻¹' BO) + (ν.prod μ) BF ≤ P/J+q
    rw [hProd]
    exact add_le_add (count_event_le_expected ν offline hoffline hJ0 hJ1 hP)
      (by simpa using count_event_le_expected (ν.prod μ) fresh hfresh one_ne_zero ENNReal.one_ne_top hq)
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (totalVariationDistance target (original s)) + μ (E s) ∂ν :=
      lintegral_mono hStep
    _ = (∫⁻ s, ENNReal.ofReal (totalVariationDistance target (original s)) ∂ν) +
        (∫⁻ s, μ (E s) ∂ν) := lintegral_add_right _ hEm
    _ ≤ _ := (add_le_add hRisk hBadge).trans_eq (by ac_rfl)

end
end DiffusionLower.Revision20261203
