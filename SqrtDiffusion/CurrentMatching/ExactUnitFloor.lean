import SqrtDiffusion.CurrentMatching.ExactNativeFloor
import SqrtDiffusion.CurrentMatching.ExactClass
import SqrtDiffusion.CurrentMatching.ExactDimension
import SqrtDiffusion.CurrentMatching.ExactSupport
import SqrtDiffusion.CurrentMatching.ExactPaddingCount
import SqrtDiffusion.CurrentMatching.ExactNativeAmbient

/-! The literal absolute exact-score preprocessing floor in every large
ambient dimension, on the current all-positive-time paired spatial class. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript ExactModel

theorem exists_unit_original_floor :
    ∃ c : ℝ, 0<c ∧ ∃ d₀ : ℕ, ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤Real.exp (c*d) →
      ∀ {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
      (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
      (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      {esc C : ℝ}, 1≤C →
      (∀ o s, A.queryCount o s=(N:ℝ≥0∞)) →
      ∀ q : ℝ≥0∞,
      (∀ I : Input d d 1 esc, I∈exactBothClass d d 1 esc C →
        (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw (N:=N) .clean 1 I.prior offline).prod fresh)≤q) →
      (∀ I : Input d d 1 esc, I∈exactBothClass d d 1 esc C →
        (∫ p, ambientConditionalLoss false A F fresh I p ∂originalTrainingLaw (N:=N) .clean 1 I.prior offline)≤(49:ℝ)/100) →
      ENNReal.ofReal ((1:ℝ)/8)≤q := by
  obtain ⟨B,hB,hBox⟩ := exists_gaussian_box_half_exponent
  obtain ⟨J,hJ,hNative⟩ := exists_repetition_native_fresh_floor hB
  let : NeZero J := ⟨hJ.ne'⟩
  obtain ⟨c,hc,d₀,hScales⟩ := ExactParameters.exists_ambient_scales hB J hJ
  refine ⟨c,hc,d₀,?_⟩
  intro d N hd hN Ω Λ T _ _ _ A F offline _ fresh _ esc C hC hExact q hCost hRisk
  have hs := hScales d N hd hN
  dsimp only at hs
  generalize hn : d/J=n at hs
  obtain ⟨hn1,hm1,hmd,hM,hCap,hPack,hNoise,hLarge⟩ := hs
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hmd
  let M := exactScoreFloorFamilySize n
  have hMp : 0<M := by omega
  let : NeZero M := ⟨hMp.ne'⟩
  obtain ⟨zPlus,zMinus,hNorm,hSep⟩ := exact_score_centers (by omega : 0<n) zero_lt_one hPack
  have hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤(Real.sqrt n)^2 := by
    simp only [Real.sq_sqrt (Nat.cast_nonneg n),hNorm,one_mul,le_refl,implies_true]
  let AP := originalPadNativePrep A
  let FP := originalPadNativeFresh F
  let off := (originalPadExtraData .clean p N).prod offline
  have hm : 0<dim n J := by omega
  have hInput (u : Euc M) (hu : ∀ i, |u i|≤B) :
      exactInput (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu ∈
        exactBothClass (dim n J) (dim n J) 1 esc C :=
    exactInput_mem hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu hC
  have hFits (u : Euc M) (hu : ∀ i, |u i|≤B) :=
    exactInput_fitsBall (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
  have hPad (u : Euc M) (hu : ∀ i, |u i|≤B) :
      originalPadUnitInput hm (ExactPadding.asPaddable (p:=p)
        (exactInput (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu)) ∈
        exactBothClass (dim n J+p) ((dim n J+p:ℕ):ℝ) 1 esc C :=
    pad_exactBoth hm _ (hFits u hu) hC (hInput u hu)
  apply hNative AP FP off fresh zPlus zMinus (0,false) zero_lt_one hZ hSep hCap (hBox M) hLarge hNoise
  · intro u hu s
    let I := exactInput (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
    have h := ExactPadding.pad_haltTime hm I A F fresh hExact s
    simpa only [I,exactInput_positive] using h
  · intro u hu
    let := signedPair_probability hMp zPlus zMinus hB u.ofLp hu
    let := isProbabilityMeasure_smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) (1:ℝ)
    let I := exactInput (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
    have h := (ExactPadding.fresh_cost_integral hm I A F offline fresh).le.trans (hCost _ (hPad u hu))
    have hpos : I.positiveOracle = oracle zPlus zMinus B u :=
      exactInput_positive hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
    rw [hpos] at h
    change (∫⁻ x, originalFreshCost AP FP (oracle zPlus zMinus B u) x
      ∂((trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod off).prod fresh)≤q at h
    exact h
  · intro u hu
    let := signedPair_probability hMp zPlus zMinus hB u.ofLp hu
    let := isProbabilityMeasure_smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) (1:ℝ)
    let I := exactInput (esc:=esc) hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
    have h := (ExactPadding.conditional_TV_integral_le hm I A F offline fresh).trans (hRisk _ (hPad u hu))
    have hpos : I.positiveOracle = oracle zPlus zMinus B u :=
      exactInput_positive hm1 hMp hB zero_lt_one le_rfl zPlus zMinus hNorm u hu
    have hTV (s) : totalVariationDistance (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) 1)
        (nativeKernel AP FP (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u) fresh s) =
        ambientConditionalLoss false AP FP fresh I s := by
      have ht := nativeKernel_TV AP FP fresh I s
      simp only [hpos] at ht
      exact ht
    apply (integral_congr_ae (Filter.Eventually.of_forall hTV)).le.trans
    change (∫ p, ambientConditionalLoss false AP FP fresh I p
      ∂originalTrainingLaw (N:=N) .clean 1 I.prior off)≤(49:ℝ)/100
    exact h

end SqrtDiffusion.CurrentMatching.ExactProduct
