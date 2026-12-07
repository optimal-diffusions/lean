import SqrtDiffusion.Predictor.NovemberSelectedPredictorMesh

/-! Final deterministic summation for the predictor part of the exact-path
bad-count bound: one actual cache and each actual paid shifted query. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

/-- Convert the exact cache and shifted-clock MSE terms to the manuscript
order after the caller verifies only their common MSE range. This preserves
the two distinct cutoffs and charges each analytic tail exactly once. -/
theorem selected_predictor_score_sum {h η L L₁ ch qCache qNode : ℝ}
    {N : ℕ} (cacheMSE : ℝ≥0∞) (nodeMSE : Fin N → ℝ≥0∞)
    (errSq factor ξLoc ξShift : ℝ≥0∞)
    (hh : 0 < h) (hη : 0 < η) (hL : 0 < L) (hL₁ : 0 < L₁)
    (hqCache : 0 < qCache) (hqNode : 0 < qNode)
    (hStep : L₁*h*L = ch) (hCache : cacheMSE ≤ errSq) (hNode : ∀ i, nodeMSE i ≤ errSq) :
    let ε := Real.sqrt (η*L)
    cacheMSE/ENNReal.ofReal ((qCache*ε)^2) +
      ∑ i : Fin N, (ξLoc+ξShift+factor*(nodeMSE i/ENNReal.ofReal ((qNode*ε)^2))) ≤
      (ENNReal.ofReal ((L₁*h)/(qCache^2*η*ch)) +
        (N:ℝ≥0∞)*factor*ENNReal.ofReal ((L₁*h)/(qNode^2*η*ch)))*errSq +
      (N:ℝ≥0∞)*(ξLoc+ξShift) := by
  dsimp only
  have hε := Real.sqrt_pos.2 (mul_pos hη hL)
  have h1 := ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (mul_pos hqCache hε))
  have h2 := ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (mul_pos hqNode hε))
  have hC := inverse_score_cut_selected hη hL hL₁ hh hqCache hStep
  have hN := inverse_score_cut_selected hη hL hL₁ hh hqNode hStep
  simp only [div_eq_mul_inv,←h1,←h2]
  -- Reintroduce real division before rewriting the two reciprocal scales.
  simp only [←div_eq_mul_inv,hC,hN]
  let A := ENNReal.ofReal ((L₁*h)/(qCache^2*η*ch))
  let B := ENNReal.ofReal ((L₁*h)/(qNode^2*η*ch))
  calc
    _ ≤ errSq*A+∑ _ : Fin N, (ξLoc+ξShift+factor*(errSq*B)) :=
      add_le_add (mul_le_mul' hCache le_rfl) (Finset.sum_le_sum fun i _ =>
        add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' (hNode i) le_rfl)))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp only [mul_add,add_mul]
      ring

end SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
