import SqrtDiffusion.Predictor.NovemberPaperSourceRetention
import SqrtDiffusion.Algorithm.NovemberPaperProbeFloor

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- Only two fields of the source schedule depend on the selected step. -/
def PaperSchedule.withSmallerStep {f w c k a b Csp : ℝ}
    (P : PaperSchedule f w c k a b Csp) {s : ℝ}
    (hs : 0 < s) (hsle : s ≤ P.step) (hsp : 0 ≤ Csp) :
    PaperSchedule f w c k a b Csp :=
  { P with
    step := s
    step_pos := hs
    step_bound :=
      (mul_le_mul_of_nonneg_left hsle (mul_nonneg P.amp_pos.le hsp)).trans P.step_bound }

/-- Shrinking by additional fixed reserves does not change the source
amplitude or analytic margin and preserves the inverse cubic bound. -/
theorem PaperSchedule.exists_reserved_step {f w c k a b Csp C A r : ℝ}
    (P : PaperSchedule f w c k a b Csp) (hsp : 0 ≤ Csp) (hr : 0 < r)
    (hC : 1 ≤ C) (hInv : 1/P.step ≤ A*C^3) :
    ∃ Q : PaperSchedule f w c k a b Csp,
      Q.amp = P.amp ∧ Q.margin = P.margin ∧ Q.step = min P.step (r/C^2) ∧
        Q.step ≤ r/C^2 ∧ 1/Q.step ≤ max A (1/r)*C^3 := by
  obtain ⟨hpos,hle,hrle,hbound⟩ :=
    SqrtDiffusion.NovemberGridPadding.SinglePath.paper_shrink_step_inverse_cube
      P.step_pos hr hC hInv
  exact ⟨P.withSmallerStep hpos hle hsp, rfl, rfl, rfl, hrle, hbound⟩

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
