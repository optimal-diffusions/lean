import DiffusionLower.Revision20261203.PreprocessingModel
import DiffusionLower.Reduction.ReferenceExecution

/-! All-background lower-bound reduction for the actual combined adaptive
execution through its first output, with risk conditional only on the data.
The reference count includes both stages; no fresh-only claim is made here. -/

open MeasureTheory Set SqrtDiffusion ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {C Ω Qy R X O : Type*} [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Qy] [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace O]

private theorem one_event_loss {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Z} (hE : MeasurableSet E) :
    P E-Q E ≤ ENNReal.ofReal (totalVariationDistance P Q) := by
  have h := abs_measureReal_sub_le_totalVariationDistance P Q E hE
  rw [measureReal_def,measureReal_def] at h
  have H := ENNReal.ofReal_le_ofReal ((le_abs_self ((P E).toReal-(Q E).toReal)).trans h)
  rwa [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top P E),ENNReal.ofReal_toReal (measure_ne_top Q E)] at H

/-- The one-event ledger for any output kernel conditional on the data,
and the physically realized independent input observations. -/
theorem data_only_event_ledger (N : ℕ) (base hidden : Measure X)
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden] {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hp0 : p ≠ 0) (hq : q ≠ ∞)
    (M : Kernel (Fin N → X) O) [IsMarkovKernel M] (target : Measure O)
    [IsProbabilityMeasure target] {E : Set O} (hE : MeasurableSet E) {τ : ℝ≥0∞}
    (hRisk : (∫⁻ D, ENNReal.ofReal (totalVariationDistance target (M D))
      ∂trainingLaw N (p • base + q • hidden)) ≤ τ) :
    target E ≤ (∫⁻ D, M D E ∂trainingLaw N base) + τ/p^N := by
  let e : (Fin N → X) → ℝ≥0∞ := fun D => M D E
  let f : (Fin N → X) → ℝ≥0∞ := fun D => target E-e D
  have hEm : Measurable e := Kernel.measurable_coe M hE
  have hRiskF : p^N*(∫⁻ D, f D ∂trainingLaw N base) ≤ τ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact (lintegral_mono' (training_public_sublaw_le N base hidden hp hq)
      (fun D => one_event_loss target (M D) hE)).trans hRisk
  have hr : (∫⁻ D, f D ∂trainingLaw N base) ≤ τ/p^N :=
    (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hp0))
      (Or.inl (ENNReal.pow_ne_top hp))).2 (by simpa only [mul_comm] using hRiskF)
  calc
    target E = ∫⁻ _ : Fin N → X, target E ∂trainingLaw N base := by
      rw [lintegral_const,measure_univ,mul_one]
    _ ≤ ∫⁻ D, e D+f D ∂trainingLaw N base := lintegral_mono (fun D => le_add_tsub)
    _ = (∫⁻ D, e D ∂trainingLaw N base)+(∫⁻ D, f D ∂trainingLaw N base) := lintegral_add_left hEm _
    _ ≤ _ := add_le_add_right hr _

variable {N : ℕ} (A : Algorithm ((Fin N → X) × Ω) Qy R O)

/-- Push forward the private seed only, keeping both the hard instance and
the observed data fixed. -/
def outputGivenData (μ : Measure Ω) (hid : C → Qy → R) : Kernel (C × (Fin N → X)) O :=
  (Kernel.id ×ₖ Kernel.const (C × (Fin N → X)) μ).map
    (fun z : (C × (Fin N → X)) × Ω => A.result (hid z.1.1) (z.1.2,z.2))

private theorem outputGivenData_measurable {hid : C → Qy → R}
    (hhid : Measurable (fun p : C × Qy => hid p.1 p.2)) :
    Measurable (fun z : (C × (Fin N → X)) × Ω => A.result (hid z.1.1) (z.1.2,z.2)) := by
  have hm : Measurable (fun z : (C × (Fin N → X)) × Ω => (z.1.1,(z.1.2,z.2))) := by fun_prop
  exact (A.measurable_result hhid).comp hm

theorem outputGivenData_markov (μ : Measure Ω) [IsProbabilityMeasure μ]
    {hid : C → Qy → R} (hhid : Measurable (fun p : C × Qy => hid p.1 p.2)) :
    IsMarkovKernel (outputGivenData A μ hid) := by
  unfold outputGivenData
  exact Kernel.IsMarkovKernel.map _ (outputGivenData_measurable A hhid)

theorem outputGivenData_apply (μ : Measure Ω) [IsProbabilityMeasure μ]
    {hid : C → Qy → R} (hhid : Measurable (fun p : C × Qy => hid p.1 p.2))
    (c : C) (D : Fin N → X) : outputGivenData A μ hid (c,D) =
      μ.map (fun ω => A.result (hid c) (D,ω)) := by
  let hf := outputGivenData_measurable A hhid
  rw [outputGivenData,Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map hf measurable_prodMk_left]
  rfl

/-- The conditional loss bound uses the same reference transcript count and
the same exact discrepancy event as the single-execution comparison. -/
theorem combined_background_query_budget
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure C) [IsProbabilityMeasure ν]
    (base : Measure X) [IsProbabilityMeasure base] (hidden : C → Measure X)
    (hHidden : ∀ c, IsProbabilityMeasure (hidden c))
    {p q : ℝ≥0∞} (hp : p ≠ ∞) (hp0 : p ≠ 0) (hq : q ≠ ∞)
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable (fun z : C × Qy => hid z.1 z.2))
    {W : C → Set Qy} (hW : MeasurableSet {z : C × Qy | z.2 ∈ W z.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {z : C × O | z.2 ∈ Γ z.1})
    (hAgree : ∀ c, ∀ y ∉ W c, hid c y = ref y)
    {vis blind a τ : ℝ≥0∞}
    (hVis : ∀ y, ν {c | y ∈ W c} ≤ vis)
    (hBlind : ∀ o, ν {c | o ∈ Γ c} ≤ blind)
    (hHalt : ((trainingLaw N base).prod μ) {w | A.Halts ref w}ᶜ = 0)
    (target : C → Measure O) (hTarget : ∀ c, IsProbabilityMeasure (target c))
    (hMass : ∀ c, a ≤ target c (Γ c))
    (hRisk : let _ := outputGivenData_markov A μ hhid;
      ∀ c, (∫⁻ D, ENNReal.ofReal (@totalVariationDistance O _ (target c)
        (outputGivenData A μ hid (c,D)) (hTarget c) inferInstance)
        ∂trainingLaw N (p • base + q • hidden c)) ≤ τ) :
    a ≤ vis*A.expectedCount ref ((trainingLaw N base).prod μ) + blind + τ/p^N := by
  let _ := outputGivenData_markov A μ hhid
  let P := (trainingLaw N base).prod μ
  let G := {z : C × O | z.2 ∈ Γ z.1}
  let K := A.referenceCoupledOutput P hid
  let _ := A.referenceCoupledOutput_isMarkov P hhid
  have hH c : MeasurableSet (Γ c) := hΓ.preimage measurable_prodMk_left
  have hEq c : (∫⁻ D, outputGivenData A μ hid (c,D) (Γ c) ∂trainingLaw N base) = K c (Γ c) := by
    have hf : Measurable (A.result (hid c)) := (A.measurable_result hhid).comp
      (show Measurable (Prod.mk c : ((Fin N → X) × Ω) → C × ((Fin N → X) × Ω)) from measurable_prodMk_left)
    rw [A.referenceCoupledOutput_apply P hhid,Measure.map_apply hf (hH c)]
    have hMeas : MeasurableSet ((fun w : (Fin N → X) × Ω => A.result (hid c) w) ⁻¹' Γ c) :=
      (hH c).preimage ((A.measurable_result hhid).comp measurable_prodMk_left)
    change _ = P ((fun w : (Fin N → X) × Ω => A.result (hid c) w) ⁻¹' Γ c)
    rw [Measure.prod_apply hMeas]
    apply lintegral_congr
    intro D
    have hf' : Measurable (fun ω : Ω => A.result (hid c) (D,ω)) := hf.comp measurable_prodMk_left
    rw [outputGivenData_apply A μ hhid,Measure.map_apply hf' (hH c)]
    rfl
  have hPoint c : a ≤ K c (Γ c)+τ/p^N := by
    let _ := hHidden c
    let _ := hTarget c
    let L : Kernel (Fin N → X) O := (outputGivenData A μ hid).comap (Prod.mk c) measurable_prodMk_left
    let _ : IsMarkovKernel L := by unfold L; infer_instance
    have h := data_only_event_ledger N base (hidden c) hp hp0 hq L (target c) (hH c) (hRisk c)
    have hL : (∫⁻ D, L D (Γ c) ∂trainingLaw N base) = K c (Γ c) := by
      simp only [L,Kernel.comap_apply]
      exact hEq c
    exact (hMass c).trans (hL ▸ h)
  have hRec := A.reference_recognition_mass (μ:=P) (ν:=ν) href hhid hW hΓ hAgree hVis hBlind hHalt
  have hh : a ≤ (ν.compProd K) G + τ/p^N := by
    rw [Measure.compProd_apply hΓ]
    have hm : Measurable (fun c => K c (Prod.mk c ⁻¹' G)) := Kernel.measurable_kernel_prodMk_left hΓ
    have hConst : (∫⁻ _ : C, τ/p^N ∂ν) = τ/p^N := by rw [lintegral_const,measure_univ,mul_one]
    rw [← hConst,← lintegral_add_left hm]
    calc
      a = ∫⁻ _ : C, a ∂ν := by rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := lintegral_mono hPoint
  exact hh.trans (add_le_add_left hRec _)

end
end DiffusionLower.Revision20261203
