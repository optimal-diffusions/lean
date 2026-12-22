import DiffusionLower.Revision20261203.PreprocessingSineExperiment
import DiffusionLower.Revision20261203.PreprocessingSignedConditionalTV
import DiffusionLower.Revision20261203.PreprocessingExposureBudget

/-! The actual conditional fresh-run signed test is bounded by the true
expected online query count, after averaging the latent training law
and both independent algorithm seeds. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

private def flipLast {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    (A × B) × C ≃ᵐ (A × C) × B :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm) |>.trans MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_flipLast {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure A) (μ : Measure B) (fresh : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure fresh] :
    MeasurePreserving flipLast ((ν.prod μ).prod fresh) ((ν.prod fresh).prod μ) := by
  have h₁ := measurePreserving_prodAssoc ν μ fresh
  have h₂ := (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ:=μ) (ν:=fresh))
  have h₃ := (measurePreserving_prodAssoc ν fresh μ).symm
  exact h₃.comp (h₂.comp h₁)

namespace SineExperiment
variable {r k N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
variable (E : SineExperiment r k N Ω S)

def randomHistory (offline : Measure Ω) : Measure (SineHistory r k N Ω) :=
  ((Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline).prod
    (Measure.pi (fun _ : Orthant r => sineParameterLaw k))

theorem randomHistory_probability (offline : Measure Ω) [IsProbabilityMeasure offline] (hk : 0<k) :
    IsProbabilityMeasure (randomHistory (r:=r) (k:=k) (N:=N) offline) := by
  let _ := sineParameterLaw_probability hk
  unfold randomHistory
  infer_instance

def conditionalOutput (F : SineFresh r N S Λ) (fresh : Measure Λ) (p : SineHistory r k N Ω) :
    Measure (SineReply r) := fresh.map (fun l => E.output F (p,l))

theorem conditionalOutput_probability (F : SineFresh r N S Λ) (fresh : Measure Λ)
    [IsProbabilityMeasure fresh] (p : SineHistory r k N Ω) :
    IsProbabilityMeasure (E.conditionalOutput F fresh p) :=
  (Measure.isProbabilityMeasure_map_iff ((E.measurable_output F).comp measurable_prodMk_left).aemeasurable).2
    inferInstance

theorem conditional_actual_fresh_test
    (F : SineFresh r N S Λ) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh] (δ : ℝ) (hk : 0<k)
    (hh : 0<E.mask) (hLo : 0<E.cutoffLo) (hHi : 0<E.cutoffHi) (hM : 0<E.minFreq)
    (hB : 1<E.spacing) (hSep : E.cutoffHi<E.spacing*E.cutoffLo) :
    let ν : Measure (SineHistory r k N Ω) := randomHistory offline
    let q := ∫⁻ p, E.onlineCost F p ∂(ν.prod fresh)
    q≠∞ →
    (∫ p, ∫ y, E.test δ (p,y) ∂(E.conditionalOutput F fresh p) ∂ν)≤
      2*(6*(k:ℝ≥0∞)⁻¹*q).toReal := by
  intro ν q hQ
  let _ : IsProbabilityMeasure ν := randomHistory_probability offline hk
  let μ := Measure.pi (fun _ : Orthant r => sineParameterLaw k)
  let σ := (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
  let _ := sineParameterLaw_probability hk
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure σ := by unfold σ; infer_instance
  have hν : ν=σ.prod μ := rfl
  let flip : (SineOfflineSeed r N Ω × SineBooks r k) × Λ ≃ᵐ
      (SineOfflineSeed r N Ω × Λ) × SineBooks r k := flipLast
  have hMap : Measure.map flip (ν.prod fresh)=(σ.prod fresh).prod μ := by
    rw [hν]
    exact (measurePreserving_flipLast σ μ fresh).map_eq
  let t : ((SineOfflineSeed r N Ω) × Λ) × SineBooks r k → ℝ :=
    fun w => E.test δ ((flip.symm w).1,E.output F (flip.symm w))
  let c : ((SineOfflineSeed r N Ω) × Λ) × SineBooks r k → ℝ≥0∞ :=
    E.onlineCost F ∘ flip.symm
  have ht : Measurable t := (E.measurable_test δ).comp
    ((measurable_fst.comp flip.symm.measurable).prodMk ((E.measurable_output F).comp flip.symm.measurable))
  have hc : Measurable c := (E.measurable_onlineCost F).comp flip.symm.measurable
  have hCost : (∫⁻ w, c w ∂((σ.prod fresh).prod μ))=q := by
    rw [← hMap,lintegral_map hc flip.measurable]
    rfl
  have hOutput : (∫ p, ∫ y, E.test δ (p,y) ∂(E.conditionalOutput F fresh p) ∂ν) =
      ∫ w, t w ∂((σ.prod fresh).prod μ) := by
    unfold conditionalOutput
    rw [signed_output_actual_conditional_integral ν fresh (E.output F) (E.measurable_output F)
      (E.test δ) (E.measurable_test δ) (E.abs_test_le_one δ),← hMap,
      integral_map flip.measurable.aemeasurable ht.aestronglyMeasurable]
    rfl
  rw [hOutput,← hCost]
  apply averaged_signed_test_charges_finite_expected_cost (σ.prod fresh) μ t ht
    (fun w => E.abs_test_le_one δ _) c hc hk (hCost.trans_ne hQ)
  intro w qW hW
  exact actual_sine_fresh_signed_count_after_offline E.offline F E.time w.1.1 w.1.2 w.2 δ
    hh E.cutoffTime hLo hHi hM hB hSep hk hW

theorem average_exposed_share (offline : Measure Ω) [IsProbabilityMeasure offline] (hk : 0<k)
    {P : ℝ≥0∞} (hPaid : (∫⁻ p, E.offlineCost p ∂(randomHistory offline))≤P)
    (hSmall : (N:ℝ≥0∞)+P≤(Fintype.card (Orthant r):ℝ≥0∞)/4) :
    (∫ p, ((E.exposure p).card:ℝ)/Fintype.card (Orthant r) ∂(randomHistory offline))≤1/4 := by
  let _ := randomHistory_probability (r:=r) (k:=k) (N:=N) offline hk
  exact average_exposed_share_from_true_offline_budget (randomHistory offline) E.exposure
    E.measurable_exposure_cells E.offlineCost E.measurable_offlineCost E.exposure_charged hPaid hSmall

end SineExperiment
end
end DiffusionLower.Revision20261203
