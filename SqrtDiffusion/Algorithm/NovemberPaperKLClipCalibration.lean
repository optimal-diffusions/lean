import SqrtDiffusion.Algorithm.NovemberPaperKLScoreAndClip
import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatAccuracy

/-! Instantiates the exact clipping threshold on the score-blind schedule
and builds the final manuscript assertion from the local exact row lemma. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open CappedFORS

theorem paperKL_exact_clip_from_heat
    (hExact : ∀ {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π],
      (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
      ∀ {v u δ ds s : ℝ}, v<u → 0<δ → v≤ -Real.log δ/2 → 1≤ds →
      Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds → 1≤s →
      sourceNumericalMesh*(ds*s+s^2)*heatDelta v u≤Oracle.noiseVariance u →
      heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u) ≤
        ENNReal.ofReal (Real.exp (-s))) :
    PaperKLExactClipProof sourceNumericalMesh := by
  intro d X π _ hm hd k i hi
  let s := PaperPhysicalInput.forsLogCoeff sourceNumericalMesh*X.L
  have hA : 0≤sourceNumericalMesh := by unfold sourceNumericalMesh; positivity
  obtain ⟨_,hk,_,_,_,hMesh,_⟩ := X.fors_schedule_valid hA
  have hk' : 0<k := hk
  have hu : X.forsClock k (i+1)<X.forsClock k i := X.forsClock_succ_lt_of_pos hk' i
  have hV : X.forsClock k (i+1) ≤ -Real.log X.δ/2 := (X.forsClock_mem hk' hi).2
  have hs : 1≤s := by
    have hL : 1≤X.L := (paper_query_log_bounds X.hAmbient X.etaPos X.etaLe X.deltaPos
      X.deltaLe X.xiPos X.xiLt).1
    have hv : 1≤PaperPhysicalInput.forsLogCoeff sourceNumericalMesh := by
      unfold PaperPhysicalInput.forsLogCoeff
      linarith only [hA]
    exact one_le_mul_of_one_le_of_one_le hv hL
  have hτ : Real.log (1 / X.forsLocalFailure sourceNumericalMesh) = s := by
    change Real.log (1/Real.exp (-s))=s
    rw [one_div,Real.log_inv,Real.log_exp,neg_neg]
  have hMesh' : sourceNumericalMesh*(X.ds*s+s^2)*
      heatDelta (X.forsClock k (i+1)) (X.forsClock k i) ≤ Oracle.noiseVariance (X.forsClock k i) := by
    have H := hMesh i
    rw [hτ] at H
    exact H
  exact hExact π hm hu X.deltaPos hV X.intrinsicOne hd hs hMesh'

end SqrtDiffusion.NovemberGridPadding.SinglePath
