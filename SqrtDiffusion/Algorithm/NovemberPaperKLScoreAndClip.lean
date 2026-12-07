import SqrtDiffusion.Algorithm.NovemberPaperKLUniformInterface
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferBudget

/-! combines the two literal CCDR local statements without changing
score, clock, or acceptance semantics between them. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open CappedFORS

abbrev PaperKLExactClipProof (A : ℝ) : Prop :=
  ∀ {d : ℕ} (X : PaperPhysicalInput d)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π],
    (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
    Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ π.support ≤ X.ds →
    let k := X.forsCount (X.forsReserve A)
    ∀ i < k, heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π)
      (X.forsClock k (i+1),X.forsClock k i) ≤ ENNReal.ofReal (X.forsLocalFailure A)

theorem paperKL_approximate_rows {A : ℝ} (hA : 0≤A)
    (hclip : PaperKLExactClipProof A) : PaperKLLocalProof A physicalFORSKLAbsoluteConstant := by
  intro d X π _ hm hd score hs εsc hraw k i hi
  have hf := X.fors_schedule_valid hA
  have hk : 0 < k := hf.2.1
  have hτ : 0 < X.forsLocalFailure A := hf.2.2.1
  exact X.forsScoreTransfer_on_clock π score hs εsc hraw hk hi hτ.le (hclip X π hm hd i hi)

theorem paper_KL_uniform_of_exact_clip {A : ℝ} (hA : 0≤A)
    (hclip : PaperKLExactClipProof A) :
    ∃ (C : ℝ) (B : PaperUniversalPredata) (K : ℝ), 1≤C ∧ 0<K ∧
      PaperKLForwardGuarantee C B K ∧ PaperKLQueryGuarantee C B K :=
  paper_KL_uniform_of_local hA physicalFORSKLAbsoluteConstant_nonneg
    (paperKL_approximate_rows hA hclip)

end SqrtDiffusion.NovemberGridPadding.SinglePath
