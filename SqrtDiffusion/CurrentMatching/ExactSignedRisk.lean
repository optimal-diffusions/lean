import SqrtDiffusion.CurrentMatching.ExactSignedQuartet
import SqrtDiffusion.CurrentMatching.ExactGaussianQuartet

/-! A quantitative conditional-TV floor for the actual repeated decoded
signed family after at most M/4 adaptive Gaussian linear measurements. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactSigned
open DiffusionLower DiffusionLower.Revision20261203 ExactGaussian

theorem exists_repetition_conditional_TV_floor {B : ℝ} (hB : 0 < B) :
    ∃ J : ℕ, 0 < J ∧ ∀ {S : Type*} [MeasurableSpace S] {M d n : ℕ} [NeZero M]
      (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν],
      4*n ≤ M →
      ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤ (stdGaussian (Euc M)) (gaussianCoordinateBox B) →
      6*Real.exp (-(M:ℝ)/32) ≤ 1/11 →
      ∀ (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) {δ : ℝ}, 0 < δ →
      (∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i-signedLabeledCenter zPlus zMinus j‖^2) →
      (4*M:ℝ)*Real.exp (-(d:ℝ)/8) ≤ 1/(256*B) →
      ∀ (K : Kernel (GaussianStage S M n) (Fin J → Fin M × Bool)) [IsMarkovKernel K],
        (5:ℝ)/8 ≤ ∫ p, totalVariationDistance
          (repeatedKernel B zPlus zMinus j₀ δ J p.2) (K p.1) ∂gaussianStageConditioned A ν n B := by
  obtain ⟨J,hJ,hfloor⟩ := exists_repetition_quartet_floor hB
  refine ⟨J,hJ,?_⟩
  intro S _ M d n _ A ν _ hCap hBox hLarge zPlus zMinus j₀ δ hδ hSep hNoise K _
  let P : Kernel (GaussianStage S M n × Euc M) (Fin J → Fin M × Bool) := (repeatedKernel B zPlus zMinus j₀ δ J).comap
    (Prod.snd : GaussianStage S M n × Euc M → Euc M) measurable_snd
  let Q : Kernel (GaussianStage S M n × Euc M) (Fin J → Fin M × Bool) := K.comap (Prod.fst : GaussianStage S M n × Euc M → GaussianStage S M n) measurable_fst
  have hmeas : Measurable (fun p : GaussianStage S M n × Euc M => totalVariationDistance
      (repeatedKernel B zPlus zMinus j₀ δ J p.2) (K p.1)) :=
    measurable_conditional_TV_kernel P Q
  apply conditioned_four_risk_five_eighths (NeZero.pos M) hCap A ν hBox hLarge _ hmeas
    (fun _ => totalVariationDistance_nonneg _ _) (fun _ => totalVariationDistance_le_one _ _)
  intro h u hu hFar
  exact hfloor zPlus zMinus j₀ hδ hSep hNoise u hu hFar (K h) inferInstance

end SqrtDiffusion.CurrentMatching.ExactSigned
