import DiffusionLower.Revision20261203.PreprocessingSineAdmitted

/-! Passage from the genuinely per-instance (training/seed-averaged)
protocol assurances to the lower bound on its worst-case fresh cost.
The hard-family averaging does not condition away any of the costs. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem lintegral_average_fixed_books {H X Λ : Type*}
    [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Λ]
    (σ : Measure H) (μ : Measure X) (fresh : Measure Λ)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure fresh]
    (f : (H × X) × Λ → ℝ≥0∞) (hf : Measurable f) {q : ℝ≥0∞}
    (hBound : ∀ X₀, (∫⁻ p : H × Λ, f ((p.1,X₀),p.2) ∂(σ.prod fresh))≤q) :
    (∫⁻ p, f p ∂((σ.prod μ).prod fresh))≤q := by
  rw [lintegral_prod _ hf.aemeasurable]
  let g : H × X → ℝ≥0∞ := fun p => ∫⁻ l, f (p,l) ∂fresh
  have hg : Measurable g := Measurable.lintegral_prod_right' hf
  change (∫⁻ p, g p ∂(σ.prod μ))≤q
  rw [lintegral_prod_symm' _ hg]
  have H (x : X) : (∫⁻ o : H, g (o,x) ∂σ)≤q := by
    let F : H × Λ → ℝ≥0∞ := fun p => f ((p.1,x),p.2)
    have hF : Measurable F :=
      hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have H' := lintegral_prod (μ:=σ) (ν:=fresh) F hF.aemeasurable
    change (∫⁻ p, F p ∂(σ.prod fresh))=∫⁻ o : H, g (o,x) ∂σ at H'
    exact H' ▸ hBound x
  exact (lintegral_mono H).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

theorem actual_sine_per_instance_physical_fresh_lower
    (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ) (δ : ℝ≥0) (hδ : (0:ℝ)<δ) (hδ1 : (δ:ℝ)≤1)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) (hD : 10*sinePaperM r η*sqrt δ≤1)
    {P q : ℝ≥0∞} (hP : (N:ℝ≥0∞)+P≤((2:ℝ≥0∞)^r)/4) :
    let k := sinePaperK r η δ
    let E : SineExperiment r k N Ω S := SineExperiment.physicalSineExperiment A time
      (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η) (sinePaperM r η) (sinePaperB r η)
    let σ := (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
    let hh : 0<E.mask := sinePaperH_pos r
    let off := fun p : SineHistory r k N Ω =>
      A.queryCount (E.physicalOracle p.2) (E.datumPhysical p,p.1.2)
    let on := fun p : SineHistory r k N Ω × Λ =>
      F.queryCount (E.physicalOracle p.1.2) ((E.datumPhysical p.1,E.savedPhysical A p.1),p.2)
    let loss := E.physicalTV hh δ A F fresh
    (∀ X : SineBooks r k, (∫⁻ o, off (o,X) ∂σ)≤P) →
    (∀ X : SineBooks r k, (∫⁻ p : SineOfflineSeed r N Ω × Λ, on ((p.1,X),p.2) ∂(σ.prod fresh))≤q) →
    (∀ X : SineBooks r k, (∫ o, loss (o,X) ∂σ)≤1/100) →
    ENNReal.ofReal ((k:ℝ)/120)≤q := by
  intro k E σ hh off on loss hOff hOn hAcc
  let μ := Measure.pi (fun _ : Orthant r => sineParameterLaw k)
  let ν := SineExperiment.randomHistory (r:=r) (k:=k) (N:=N) offline
  have hk : 0<k := (sinePaper_frequency_and_strip r hη hη1 hδ hD).1
  let _ := sineParameterLaw_probability hk
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure σ := by unfold σ; infer_instance
  let _ : IsProbabilityMeasure ν := SineExperiment.randomHistory_probability offline hk
  have hν : ν=σ.prod μ := rfl
  let repeated := fun p : SineHistory r k N Ω => fun l : Λ =>
    SineExperiment.physical_sine_conditional_native_comparison A F time
      E.mask E.cutoffTime E.cutoffLo E.cutoffHi E.minFreq E.spacing hh δ fresh p l
  have hOffEq (p : SineHistory r k N Ω) : E.offlineCost p=off p :=
    (repeated p (Classical.choice (nonempty_of_isProbabilityMeasure fresh))).1
  have hOnEq (p : SineHistory r k N Ω × Λ) : E.onlineCost (nativeSineFresh F) p=on p :=
    (repeated p.1 p.2).2.1
  have hM₀ : Measurable off := by
    rw [show off=E.offlineCost from (funext hOffEq).symm]
    exact E.measurable_offlineCost
  have hM₁ : Measurable on := by
    rw [show on=E.onlineCost (nativeSineFresh F) from (funext hOnEq).symm]
    exact E.measurable_onlineCost (nativeSineFresh F)
  have hO : (∫⁻ p, off p ∂ν)≤P := by
    rw [hν,lintegral_prod_symm' _ hM₀]
    exact (lintegral_mono hOff).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  have hF : (∫⁻ p, on p ∂(ν.prod fresh))≤q :=
    lintegral_average_fixed_books σ μ fresh on hM₁ hOn
  have hI : Integrable loss ν := E.physicalTV_integrable hh δ A F fresh ν
  have hTV : (∫ p, loss p ∂ν)≤1/100 := by
    rw [hν,integral_prod_symm _ hI]
    exact (integral_mono hI.integral_prod_right (integrable_const _) hAcc).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  refine (actual_sine_calibrated_physical_preprocessing_TV_lower A F offline fresh time δ hδ hδ1
    hη hη1 hD hP hO ⟨hI,hTV⟩).trans hF

end
end DiffusionLower.Revision20261203
