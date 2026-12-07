import SqrtDiffusion.Predictor.ChebyshevAnalytic
import SqrtDiffusion.Predictor.HullGeometry
import Mathlib.Tactic.Positivity

/-!
# The narrow ellipse parameter `ρ_J = 1 + c_ρ/J`: admissibility and interface

The `RhoJ` modules re-run the exact-score direct coarse trajectory chain with the Bernstein
ellipse parameter `ρ_J = 1 + c_ρ/J` of `eq:approximate-auxiliary-points` instead of the fixed
`ρ_* = 26/25` hard-wired in the `Coarse*` modules.  Every copied declaration takes the constant
`cρ` as its first explicit argument; the ellipse parameter is `rhoJ cρ J`.

The class `RhoJOK J cρ` records the numerical range used throughout: `0 < cρ ≤ 3` and
`cρ ≤ J/20`, so that `1 < ρ_J ≤ 21/20` (the range of the hull geometry) and
`ρ_J^{r} ≤ e^{c_ρ} ≤ e^3 ≤ 27` for all `r ≤ J`.  There is no lower bound on `cρ` beyond
positivity: the constant 54 of `rhoJ_coeff_54` and `rhoJ_interp_54` comes from the maximum
principle on the Joukowski annulus (`norm_le_on_realPanel_of_analytic`: the bound on the Bernstein
ellipse curve controls `f` on the real panel, hence at the nodes) and the nodal coefficient bound,
not from the aliasing estimate `4(1 + 1/cρ)`.
-/

noncomputable section

namespace SqrtDiffusion.RhoJ

/-- The narrow Bernstein parameter `ρ_J = 1 + c_ρ/J` (alias of `Predictor.rhoJ`). -/
abbrev rhoJ (cρ : ℝ) (J : ℕ) : ℝ := Predictor.rhoJ cρ J

/-- Admissible range of the constant `c_ρ` for `J` nodes. -/
class RhoJOK (J : ℕ) (cρ : ℝ) : Prop where
  c_pos : 0 < cρ
  c_le_three : cρ ≤ 3
  c_le_J : cρ ≤ (J : ℝ) / 20
  J_pos : 0 < J

variable (cρ : ℝ) (J : ℕ) [RhoJOK J cρ]

theorem RhoJOK.c_pos' (cρ : ℝ) (J : ℕ) [RhoJOK J cρ] : 0 < cρ :=
  RhoJOK.c_pos (J := J)

theorem RhoJOK.c_nonneg' (cρ : ℝ) (J : ℕ) [RhoJOK J cρ] : 0 ≤ cρ := (RhoJOK.c_pos' cρ J).le

theorem rhoJ_gt_one : 1 < rhoJ cρ J := by
  have h : 0 < cρ / (J : ℝ) := div_pos (RhoJOK.c_pos' cρ J) (by exact_mod_cast RhoJOK.J_pos (cρ := cρ))
  change 1 < 1 + cρ / J
  linarith

theorem rhoJ_ge_one : 1 ≤ rhoJ cρ J := (rhoJ_gt_one cρ J).le

theorem rhoJ_pos : 0 < rhoJ cρ J := lt_trans one_pos (rhoJ_gt_one cρ J)

open Mathlib.Meta.Positivity Qq in
/-- `positivity` extension: `ρ_J = 1 + c_ρ/J` is positive under `RhoJOK`. -/
@[positivity rhoJ _ _]
meta def evalRhoJ : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(rhoJ $c $J) =>
    let inst ← synthInstanceQ q(RhoJOK $J $c)
    assumeInstancesCommute
    pure (.positive q(@rhoJ_pos $c $J $inst))
  | _, _, _ => throwError "not rhoJ"

theorem rhoJ_le_21_20 : rhoJ cρ J ≤ 21 / 20 :=
  (Predictor.rhoJ_range (RhoJOK.J_pos (cρ := cρ)) (RhoJOK.c_nonneg' cρ J)
    (RhoJOK.c_le_J (J := J))).2

theorem rhoJ_range : 1 ≤ rhoJ cρ J ∧ rhoJ cρ J ≤ 21 / 20 :=
  ⟨rhoJ_ge_one cρ J, rhoJ_le_21_20 cρ J⟩

/-- `ρ_J^r ≤ e^{3}` for `r ≤ J`. -/
theorem rhoJ_pow_le (r : ℕ) (hr : r ≤ J) : rhoJ cρ J ^ r ≤ Real.exp 3 :=
  (Predictor.rhoJ_pow_le_exp_of_le (RhoJOK.c_nonneg' cρ J) (RhoJOK.J_pos (cρ := cρ)) hr).trans
    (Real.exp_le_exp.mpr (RhoJOK.c_le_three (J := J)))

theorem exp_three_le : Real.exp 3 ≤ 27 := by
  have h := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have : Real.exp 1 ≤ 2.7182818286 := h.le
  have hp : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ hp this 3
    _ ≤ 27 := by norm_num

/-- **Nodal coefficient bound at `ρ_J`**: for nodal data of norm at most `M`, every scaled DCT-I
mode satisfies `ρ_J^r ‖c_r‖ ≤ 54 M` (the constant of the fixed-ellipse bound at `ρ_*`). -/
theorem rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_54 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (hJ : J = N + 1)
    (v : Fin (N + 1) → E) {M : ℝ} (hv : ∀ j, ‖v j‖ ≤ M) (r : Fin (N + 1)) :
    rhoJ cρ J ^ (r : ℕ) * ‖Predictor.lobattoChebyshevCoefficient N v r‖ ≤ 54 * M := by
  have hr : (r : ℕ) ≤ J := by
    have := r.isLt
    omega
  have h1 := rhoJ_pow_le cρ J r hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hv 0)
  have hM : ‖v‖ ≤ M := (pi_norm_le_iff_of_nonneg hM0).mpr hv
  have h2 := Predictor.norm_lobattoChebyshevCoefficient_le_two hN v r
  have he := exp_three_le
  calc _ ≤ Real.exp 3 * (2 * M) :=
        mul_le_mul h1 (h2.trans (by linarith)) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ 27 * (2 * M) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = 54 * M := by ring


section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
open Metric Set in
/-- **Maximum principle on the real panel.** If `f` is analytic on a neighbourhood of the filled
Bernstein ellipse `E_ρ([a, b])` and bounded by `M` on its boundary curve, then `‖f t‖ ≤ M` for
every `t ∈ [a, b]` (maximum principle on the closed Joukowski annulus
`ρ⁻¹ ≤ ‖w‖ ≤ ρ`, which the Joukowski map sends onto the filled ellipse). -/
theorem norm_le_on_realPanel_of_analytic {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1 < ρ)
    (hf : Predictor.AnalyticOnBernsteinEllipse a b ρ M f) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f (t : ℂ)‖ ≤ M := by
  obtain ⟨U, hU, hd, hsub, hM⟩ := hf
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hlt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  obtain ⟨hout, hin⟩ := Predictor.pullback_sphere_bounds hM
  set K : Set ℂ := closedBall (0 : ℂ) ρ \ ball 0 ρ⁻¹ with hK
  have hKΩ : K ⊆ Predictor.pullbackDomain a b U := by
    intro w hw
    have h2 : ‖w‖ ≤ ρ := by simpa using hw.1
    have h1 : ρ⁻¹ ≤ ‖w‖ := by simpa using hw.2
    refine ⟨?_, hsub (Predictor.joukowskiImage_mem_filled hρ.le h1 h2)⟩
    intro h; rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 hρ')
  have hKc : IsClosed K := isClosed_closedBall.sdiff isOpen_ball
  have hKb : Bornology.IsBounded K := (isBounded_closedBall).subset sdiff_subset
  have hdiff : DifferentiableOn ℂ (Predictor.joukowskiPullback a b f) (closure K) := by
    rw [hKc.closure_eq]
    exact (Predictor.differentiableOn_pullback a b hU hd).mono hKΩ
  have hfr : ∀ w ∈ frontier K, ‖Predictor.joukowskiPullback a b f w‖ ≤ M := by
    intro w hw
    have h1 : frontier K ⊆ sphere (0 : ℂ) ρ ∪ sphere (0 : ℂ) ρ⁻¹ := by
      refine (frontier_inter_subset (closedBall (0 : ℂ) ρ) (ball (0 : ℂ) ρ⁻¹)ᶜ).trans ?_
      rw [frontier_closedBall _ hρ0.ne', frontier_compl, frontier_ball _ hρ'.ne']
      rintro w (⟨h, _⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    rcases h1 hw with h | h
    · exact hout w h
    · exact hin w h
  obtain ⟨w, hw, -, hImg⟩ := Predictor.exists_unit_circle_joukowskiImage hab ht
  have hwK : w ∈ K := by
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hw]; exact hρ.le), ?_⟩
    rw [mem_ball_zero_iff, not_lt, hw]; exact hlt.le
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hKb hdiff.diffContOnCl hfr
    (subset_closure hwK)
  simpa [Predictor.joukowskiPullback, hImg] using this

omit [CompleteSpace V] in
/-- Analytic coefficient bound on the narrow ellipse, with the constant `54` of the fixed
ellipse bound.  Only `0 < c_ρ` is used: the nodal data are bounded by `M` through
`norm_le_on_realPanel_of_analytic`. -/
theorem rhoJ_coeff_54 {N : ℕ} [RhoJOK (N + 1) cρ] (hN : 0 < N) {a b M : ℝ} {f : ℂ → V}
    (hab : a < b) (hf : Predictor.AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) (r : Fin (N + 1)) :
    rhoJ cρ (N + 1) ^ (r : ℕ) *
      ‖Predictor.lobattoChebyshevCoefficient N (Predictor.lobattoNodalData hN a b f) r‖ ≤ 54 * M :=
  rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_54 cρ (N + 1) hN rfl _
    (fun j => norm_le_on_realPanel_of_analytic hab (rhoJ_gt_one cρ (N + 1)) hf
      (Predictor.lobattoNode_mem (by omega : 2 ≤ N + 1) a b hab.le j)) r

omit [CompleteSpace V] in
/-- Analytic interpolant bound on the narrow ellipse with the constant `54 J`. -/
theorem rhoJ_interp_54 {N : ℕ} [RhoJOK (N + 1) cρ] (hN : 0 < N) {a b M : ℝ} {f : ℂ → V}
    (hab : a < b) (hf : Predictor.AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) {z : ℂ}
    (hz : z ∈ Predictor.joukowskiFilledEllipse a b (rhoJ cρ (N + 1))) :
    ‖Predictor.lobattoInterpolateC N a b (Predictor.lobattoNodalData hN a b f) z‖ ≤
      (N + 1) * (54 * M) := by
  rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse] at hz
  refine (Predictor.norm_chebyshevReconstructC_le_sum hab _ hz).trans ?_
  calc ∑ r : Fin (N + 1), rhoJ cρ (N + 1) ^ (r : ℕ) *
        ‖Predictor.lobattoChebyshevCoefficient N (Predictor.lobattoNodalData hN a b f) r‖
      ≤ ∑ _r : Fin (N + 1), 54 * M :=
        Finset.sum_le_sum fun r _ => rhoJ_coeff_54 cρ hN hab hf r
    _ = _ := by simp

end Analytic

end SqrtDiffusion.RhoJ
