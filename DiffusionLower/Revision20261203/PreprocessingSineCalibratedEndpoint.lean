import DiffusionLower.Revision20261203.PreprocessingSinePhysicalRate
import DiffusionLower.Revision20261203.PreprocessingSineCalibrated

/-! The actual finite physical very-small-smoothing rate with explicit
manuscript-order constants and true conditional output TV. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4100000

variable {r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem actual_sine_calibrated_physical_preprocessing_TV_lower
    (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ) (δ : ℝ≥0) (hδ : (0:ℝ)<δ) (hδ1 : (δ:ℝ)≤1)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) (hD : 10*sinePaperM r η*sqrt δ≤1)
    {P : ℝ≥0∞} (hP : (N:ℝ≥0∞)+P≤((2:ℝ≥0∞)^r)/4) :
    let k := sinePaperK r η δ
    let E : SineExperiment r k N Ω S := SineExperiment.physicalSineExperiment A time
      (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η)
      (sinePaperM r η) (sinePaperB r η)
    let ν : Measure (SineHistory r k N Ω) := SineExperiment.randomHistory offline
    let hh : 0<E.mask := by change (0:ℝ)<1/(1000*(r+1:ℕ)); positivity
    let off := fun p : SineHistory r k N Ω =>
      A.queryCount (E.physicalOracle p.2) (E.datumPhysical p,p.1.2)
    let on := fun p : SineHistory r k N Ω × Λ =>
      F.queryCount (E.physicalOracle p.1.2) ((E.datumPhysical p.1,E.savedPhysical A p.1),p.2)
    let loss := E.physicalTV hh δ A F fresh
    (∫⁻ p, off p ∂ν)≤P →
    (Integrable loss ν ∧ (∫ p, loss p ∂ν)≤1/100) →
    ENNReal.ofReal ((k:ℝ)/120)≤∫⁻ p, on p ∂(ν.prod fresh) := by
  intro k E ν hh off on loss hPaid hRisk
  obtain ⟨hk,hNoise,hFreq⟩ := sinePaper_frequency_and_strip r hη hη1 hδ hD
  have H := sine_abs_scale_numeric r hη hη1 sineAbsCutoffLip_spec.1
  dsimp only at H
  obtain ⟨_,_,_,_,hM,hLo,hHi,hB,hSep,hStrip,_,_⟩ := H
  have hB0 := sinePaperB_ge_primitive r hη hη1
  have hB' : 1<E.spacing := hB.trans_le hB0
  have hSep' : E.cutoffHi<E.spacing*E.cutoffLo :=
    hSep.trans_le (mul_le_mul_of_nonneg_right hB0 hLo.le)
  let _ : IsProbabilityMeasure ν := SineExperiment.randomHistory_probability offline hk
  have hPk : (N:ℝ≥0∞)+P≤(Fintype.card (Orthant r):ℝ≥0∞)/4 := by
    rw [SineExperiment.orthant_card]
    push_cast
    exact hP
  have transport (p : SineHistory r k N Ω) (l : Λ) :=
    SineExperiment.physical_sine_conditional_native_comparison A F time
      E.mask E.cutoffTime E.cutoffLo E.cutoffHi E.minFreq E.spacing hh δ fresh p l
  have hOffEq (p : SineHistory r k N Ω) : E.offlineCost p=off p :=
    (transport p (Classical.choice (nonempty_of_isProbabilityMeasure fresh))).1
  have hOnEq (p : SineHistory r k N Ω × Λ) : E.onlineCost (nativeSineFresh F) p=on p :=
    (transport p.1 p.2).2.1
  have hTV (p : SineHistory r k N Ω) : E.conditionalTV δ hh (nativeSineFresh F) fresh p≤loss p :=
    (transport p (Classical.choice (nonempty_of_isProbabilityMeasure fresh))).2.2
  let _ : ProbabilityTheory.IsMarkovKernel (E.targetKernel δ) := E.targetKernel_markov δ hh
  have hNativeInt : Integrable (E.conditionalTV δ hh (nativeSineFresh F) fresh) ν :=
    integrable_conditional_TV_kernel ν (E.targetKernel δ) (E.outputKernel (nativeSineFresh F) fresh)
  have hNativeRisk : (∫ p, E.conditionalTV δ hh (nativeSineFresh F) fresh p ∂ν)≤1/100 :=
    (integral_mono hNativeInt hRisk.1 hTV).trans hRisk.2
  have hNativePaid : (∫⁻ p, E.offlineCost p ∂ν)≤P := by
    simp_rw [hOffEq]
    exact hPaid
  have hMain := E.actual_sine_finite_preprocessing_TV_lower (nativeSineFresh F) offline fresh δ hk hh
    hLo hHi (zero_lt_one.trans_le hM) hB' hSep' hδ1 hFreq hStrip hNoise hPk hNativePaid hNativeRisk
  simp_rw [hOnEq] at hMain
  exact hMain

end
end DiffusionLower.Revision20261203
