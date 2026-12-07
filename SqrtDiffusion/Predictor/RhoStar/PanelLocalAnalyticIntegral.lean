import SqrtDiffusion.Predictor.DirectOperatorBounds
import SqrtDiffusion.Predictor.PicardJacobian
import SqrtDiffusion.Predictor.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # The actual complex finite integral with panel-local analytic data
No common holomorphic continuation across different panels is assumed. -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Predictor
variable (cρ : ℝ)
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {J : ℕ}
variable [RhoStarOK J cρ]

/-- Analyticity belongs separately to each panel, with its own function and actual nodal match. -/
theorem norm_coarseNodalIntegralC_le_of_panel_analytic [CompleteSpace V] (hJ : 2≤J) (s : ℝ)
    {h : ℝ} (hh : 0<h) (v : Fin J → Fin J → V) (f : Fin J → ℂ → V)
    {M : ℝ} (q : Fin J)
    (hf : ∀ j, j≤q → AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (rhoJ cρ J) M (f j))
    (hv : ∀ j, j≤q → ∀ r, f j (lobattoNode J hJ
      (directCoarseEndpoint J s h j.castSucc) (directCoarseEndpoint J s h j.succ) r : ℂ)=v j r)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseNodalIntegralC hJ s h v q u‖≤216*(J:ℝ)*M*‖u-(s:ℂ)‖ := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hb := norm_directCoarseNodalIntegralC_le_mul_norm_sub hN s hh v q
    (rhoJ_ge_one cρ (N+1)) (by linarith [rhoJ_gt_one cρ (N+1), rhoJ_le_21_20 cρ (N+1)] : (rhoJ cρ (N+1))≤2)
    (D := ((N+1:ℕ):ℝ)*(54*M)) (fun j hj w hw => ?_) hu
  · simpa only [coarseNodalIntegralC,Nat.add_sub_cancel,Fin.cast_eq_self] using
      hb.trans_eq (by ring)
  · have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h j.castSucc)
        (directCoarseEndpoint (N+1) s h j.succ) (f j)=v j := by
      funext r
      exact hv j hj r
    have hb := rhoJ_interp_54 cρ hN (sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh j)) (hf j hj)
      (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
    rw [hd] at hb
    simpa only [Nat.cast_add,Nat.cast_one] using hb

end SqrtDiffusion.RhoStar
