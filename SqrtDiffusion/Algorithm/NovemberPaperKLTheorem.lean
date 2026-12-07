import SqrtDiffusion.Algorithm.NovemberPaperKLClipCalibration
import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatRowAccuracy
import SqrtDiffusion.Algorithm.NovemberPaperKLQueryMajorant

/-! End-to-end forward KL and score-query guarantees for the same
literal rare-branch sampler, including the actual clipped CCDR fallback. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open CappedFORS

theorem paperKL_exact_clip : PaperKLExactClipProof sourceNumericalMesh := by
  apply paperKL_exact_clip_from_heat
  intro d π _ hm v u δ ds s hvu hδ hv hds hd hs hmesh
  exact heatRowKL_exact_numerical π (Nat.cast_nonneg d) hm hvu hδ hv hds hd hs hmesh

/-- The paper's forward KL accuracy and expected/high-probability score
complexity, with the constants fixed before the dimension and the data. -/
theorem paper_counted_sampler_KL_theorem :
    ∃ (C : ℝ) (B : PaperUniversalPredata) (K : ℝ), 1≤C ∧ 0<K ∧
      PaperKLForwardGuarantee C B K ∧ PaperKLQueryGuarantee C B K :=
  paper_KL_uniform_of_exact_clip (by unfold sourceNumericalMesh; positivity) paperKL_exact_clip

end SqrtDiffusion.NovemberGridPadding.SinglePath
