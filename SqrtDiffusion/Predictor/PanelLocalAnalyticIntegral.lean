import SqrtDiffusion.Predictor.DirectOperatorBounds
import SqrtDiffusion.Predictor.PicardJacobian

/-! # The actual complex finite integral with panel-local analytic data
No common holomorphic continuation across different panels is assumed. -/
noncomputable section
namespace SqrtDiffusion.Predictor
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {J : ℕ}

/-- The literal complex nodal integral, with the manuscript's number-of-nodes index. -/
def coarseNodalIntegralC (hJ : 2≤J) (s h : ℝ) (v : Fin J → Fin J → V)
    (q : Fin J) (u : ℂ) : V :=
  directCoarseNodalIntegralC (by omega : 0<J-1) s h
    (fun i j => v (Fin.cast (by omega) i) (Fin.cast (by omega) j))
    (Fin.cast (by omega) q) u

theorem coarseNodalIntegralC_real (hJ : 2≤J) (s : ℝ) {h : ℝ} (hh : 0<h)
    (v : Fin J → Fin J → V) (q : Fin J) {t : ℝ}
    (ht : t∈directCoarsePanel J s h q) :
    coarseNodalIntegralC hJ s h v q (t:ℂ)=directCoarseNodalIntegral hJ s h v t := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  simpa only [coarseNodalIntegralC,Nat.add_sub_cancel,Fin.cast_eq_self] using
    directCoarseNodalIntegralC_ofReal (by omega : 0<N) s hh v q ht

theorem differentiable_coarseNodalIntegralC (hJ : 2≤J) (s h : ℝ)
    (v : Fin J → Fin J → V) (q : Fin J) :
    Differentiable ℂ (coarseNodalIntegralC hJ s h v q) := by
  intro u
  exact (hasDerivAt_directCoarseNodalIntegralC (by omega : 0<J-1) _ _ _ _ u).differentiableAt

/-- Analyticity belongs separately to each panel, with its own function and actual nodal match. -/
theorem norm_coarseNodalIntegralC_le_of_panel_analytic [CompleteSpace V] (hJ : 2≤J) (s : ℝ)
    {h : ℝ} (hh : 0<h) (v : Fin J → Fin J → V) (f : Fin J → ℂ → V)
    {M : ℝ} (q : Fin J)
    (hf : ∀ j, j≤q → AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (26/25) M (f j))
    (hv : ∀ j, j≤q → ∀ r, f j (lobattoNode J hJ
      (directCoarseEndpoint J s h j.castSucc) (directCoarseEndpoint J s h j.succ) r : ℂ)=v j r)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarseNodalIntegralC hJ s h v q u‖≤216*(J:ℝ)*M*‖u-(s:ℂ)‖ := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hb := norm_directCoarseNodalIntegralC_le_mul_norm_sub hN s hh v q
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤2)
    (D := ((N+1:ℕ):ℝ)*(54*M)) (fun j hj w hw => ?_) hu
  · simpa only [coarseNodalIntegralC,Nat.add_sub_cancel,Fin.cast_eq_self] using
      hb.trans_eq (by ring)
  · have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h j.castSucc)
        (directCoarseEndpoint (N+1) s h j.succ) (f j)=v j := by
      funext r
      exact hv j hj r
    have hb := norm_lobattoInterpolateC_le_of_analytic_ge hN
      (sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh j))
      (by norm_num : (1.04:ℝ)≤26/25) (hf j hj)
      (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
    rw [hd] at hb
    simpa only [Nat.cast_add,Nat.cast_one] using hb

end SqrtDiffusion.Predictor
