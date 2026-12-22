import SqrtDiffusion.CurrentMatching.ExactDecodedRun
import SqrtDiffusion.CurrentMatching.ExactSignedRisk
import SqrtDiffusion.CurrentMatching.ExactGaussianConditioning

/-! The 0.49 conditional-TV obstruction for actual OriginalPrep/Fresh
programs on the physical repeated exact-score family, before final dimension
and exponential-budget calibration. Infinite fresh cost is retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear

theorem exists_repetition_native_fresh_floor {B : ℝ} (hB : 0<B) :
    ∃ J : ℕ, 0<J ∧ ∀ [NeZero J] {M n N : ℕ} [NeZero M]
      {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
      (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
      (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      (zPlus zMinus : Fin M → Euc n) (_j₀ : Fin M × Bool) {R δ : ℝ},
      0<δ → (∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤R^2) →
      (∀ i k, i≠k → δ*n≤‖signedLabeledCenter zPlus zMinus i-signedLabeledCenter zPlus zMinus k‖^2) →
      4*(N*J*(n+2))≤M →
      ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B) →
      6*Real.exp (-(M:ℝ)/32)≤1/11 →
      (4*M:ℝ)*Real.exp (-(n:ℝ)/8)≤1/(256*B) →
      (∀ u : Euc M, (∀ i, |u i|≤B) → ∀ s, A.haltTime (oracle (J:=J) zPlus zMinus B u) s=N) →
      ∀ q : ℝ≥0∞,
      (∀ (u : Euc M) (hu : ∀ i, |u i|≤B),
        let _ := signedPair_probability (NeZero.pos M) zPlus zMinus hB u.ofLp hu
        (∫⁻ p, originalFreshCost A F (oracle zPlus zMinus B u) p
          ∂((trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod offline).prod fresh)≤q) →
      (∀ (u : Euc M) (hu : ∀ i, |u i|≤B),
        let _ := signedPair_probability (NeZero.pos M) zPlus zMinus hB u.ofLp hu
        let _ := isProbabilityMeasure_smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ
        (∫ p, totalVariationDistance (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ)
          (nativeKernel A F (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u) fresh p)
          ∂(trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod offline)≤(49:ℝ)/100) →
      ENNReal.ofReal ((1:ℝ)/8)≤q := by
  obtain ⟨J,hJ,hFloor⟩ := ExactSigned.exists_repetition_conditional_TV_floor hB
  refine ⟨J,hJ,?_⟩
  intro _ M n N _ Ω Λ T _ _ _ A F offline _ fresh _ zPlus zMinus j₀ R δ hδ hZ hSep hCap hBox hLarge hNoise hExact q hCost hRisk
  by_cases hq : q=∞
  · simp [hq]
  let steps := twoPhase A zPlus zMinus B
  let L := scalarScheduleProgram steps
  let ν := scalarSeedLaw (M:=M) (n:=n) (J:=J) (N:=N) offline
  let K0 := stageZeroKernel (M:=M) (ℓ:=steps.length) A F fresh
  let K := K0.map (decode zPlus zMinus j₀ J)
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map K0 (measurable_decode zPlus zMinus j₀ J)
  let g := fun p : ScalarStage M n J N steps.length Ω × Euc M =>
    totalVariationDistance (ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J p.2) (K p.1)
  have hg : Measurable g :=
    measurable_conditional_TV_kernel
      ((ExactSigned.repeatedKernel B zPlus zMinus j₀ δ J).comap Prod.snd measurable_snd)
      (K.comap Prod.fst measurable_fst)
  have hUniform (u : Euc M) (hu : ∀ i, |u i|≤B) :
      (∫ s, g (L.runStage s u steps.length,u) ∂ν) ≤ (49:ℝ)/100+q.toReal := by
    let := signedPair_probability (NeZero.pos M) zPlus zMinus hB u.ofLp hu
    let := isProbabilityMeasure_smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ
    have hdec := integral_decoded_run_le hB hδ u hu zPlus zMinus hZ j₀ A F offline fresh (hExact u hu)
    have hsupp := suppressed_conditional_TV_le A F (oracle zPlus zMinus B u) (measurable_oracle zPlus zMinus B u)
      ((trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod offline)
      fresh (smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) δ) hq
      (by norm_num : 0≤(49:ℝ)/100) (hCost u hu) (hRisk u hu)
    exact hdec.trans hsupp
  have hUpper := ExactGaussian.integral_conditioned_le L ν hBox g hg
    (fun _ => totalVariationDistance_nonneg _ _) (fun _ => totalVariationDistance_le_one _ _) hUniform
  have hCap' : 4*steps.length≤M := by
    rw [twoPhase_length]
    exact hCap
  have hLower := hFloor L ν hCap' hBox hLarge zPlus zMinus j₀ hδ hSep hNoise K
  have hReal : (5:ℝ)/8≤(49:ℝ)/100+q.toReal := hLower.trans hUpper
  exact (ENNReal.ofReal_le_iff_le_toReal hq).2 (by linarith)

end SqrtDiffusion.CurrentMatching.ExactProduct
