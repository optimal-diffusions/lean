import SqrtDiffusion.Predictor.ChebyshevAnalytic
import SqrtDiffusion.Predictor.HullGeometry
import Mathlib.Tactic.Positivity

/-!
# The wide ellipse parameter `ρ_* = 26/25`: admissibility and interface

The `RhoStar` modules are the record-free copy of the exact-score direct coarse trajectory chain at
the *wide* Bernstein ellipse parameter `ρ ∈ [26/25, 21/20]` (in particular `ρ_* = 26/25 = 1.04`), obtained
from the `RhoJ` modules (themselves a record-free copy of the `Coarse*` modules) by the text
transformation `RhoJ ↦ RhoStar`, `RhoJOK ↦ RhoStarOK`, except for this file.  As in `RhoJ`, every copied
declaration takes `cρ : ℝ` as first explicit argument and the ellipse parameter is `rhoJ cρ J = 1 + cρ/J`
(the name is kept so that the copied modules are unchanged).  The only difference from `RhoJ` is the
admissible range.  `RhoStarOK J cρ` asks `J/25 ≤ cρ ≤ J/20`, i.e. `26/25 ≤ ρ ≤ 21/20`: the hull
lemmas need `ρ ≤ 21/20`, and the Chebyshev coefficient bound `ρ^r ‖c_r‖ ≤ 54 M` is the analytic one for
`ρ ≥ 1.04` (`rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge`), which replaces the
`ρ_J^J ≤ e^3` shortcut of `RhoJ`.  The fixed ellipse of the exact-score construction is the instance
`cρ = J/25` (`rhoJ_wide : rhoJ (J/25) J = 26/25`).
-/

noncomputable section

namespace SqrtDiffusion.RhoStar

/-- The Bernstein parameter `ρ = 1 + c_ρ/J` (alias of `Predictor.rhoJ`). -/
abbrev rhoJ (cρ : ℝ) (J : ℕ) : ℝ := Predictor.rhoJ cρ J

/-- Admissible range of `c_ρ` for the wide chain: `26/25 ≤ ρ ≤ 21/20`. -/
class RhoStarOK (J : ℕ) (cρ : ℝ) : Prop where
  J_pos : 0 < J
  c_ge : (J : ℝ) / 25 ≤ cρ
  c_le_J : cρ ≤ (J : ℝ) / 20

variable (cρ : ℝ) (J : ℕ) [RhoStarOK J cρ]

theorem RhoStarOK.c_pos {J : ℕ} {cρ : ℝ} [RhoStarOK J cρ] : 0 < cρ := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast RhoStarOK.J_pos (cρ := cρ)
  have := RhoStarOK.c_ge (J := J) (cρ := cρ)
  linarith

theorem RhoStarOK.c_nonneg {J : ℕ} {cρ : ℝ} [RhoStarOK J cρ] : 0 ≤ cρ := (RhoStarOK.c_pos (J := J)).le

theorem RhoStarOK.c_pos' (cρ : ℝ) (J : ℕ) [RhoStarOK J cρ] : 0 < cρ := RhoStarOK.c_pos (J := J)

theorem RhoStarOK.c_nonneg' (cρ : ℝ) (J : ℕ) [RhoStarOK J cρ] : 0 ≤ cρ := (RhoStarOK.c_pos' cρ J).le

/-- The wide instance: `c_ρ = J/25` is admissible for `J > 0`. -/
theorem rhoStarOK_wide {J : ℕ} (hJ : 0 < J) : RhoStarOK J ((J : ℝ) / 25) :=
  ⟨hJ, le_rfl, by
    have : (0 : ℝ) < J := by exact_mod_cast hJ
    linarith⟩

/-- `ρ_* = 26/25` is `1 + c_ρ/J` for `c_ρ = J/25`. -/
theorem rhoJ_wide {J : ℕ} (hJ : 0 < J) : rhoJ ((J : ℝ) / 25) J = 26 / 25 := by
  have : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  change 1 + ((J : ℝ) / 25) / J = 26 / 25
  field_simp
  norm_num

theorem rhoJ_ge_wide : (26 / 25 : ℝ) ≤ rhoJ cρ J := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast RhoStarOK.J_pos (cρ := cρ)
  have h := RhoStarOK.c_ge (J := J) (cρ := cρ)
  change (26 / 25 : ℝ) ≤ 1 + cρ / J
  have : (1 : ℝ) / 25 ≤ cρ / J := by
    rw [le_div_iff₀ hJ]; linarith
  linarith

theorem rhoJ_ge_one_four : (1.04 : ℝ) ≤ rhoJ cρ J := by
  have := rhoJ_ge_wide cρ J
  norm_num at this ⊢
  linarith

theorem rhoJ_gt_one : 1 < rhoJ cρ J := by
  have := rhoJ_ge_wide cρ J
  linarith

theorem rhoJ_ge_one : 1 ≤ rhoJ cρ J := (rhoJ_gt_one cρ J).le

theorem rhoJ_pos : 0 < rhoJ cρ J := lt_trans one_pos (rhoJ_gt_one cρ J)

open Mathlib.Meta.Positivity Qq in
/-- `positivity` extension: `ρ = 1 + c_ρ/J` is positive under `RhoStarOK`. -/
@[positivity rhoJ _ _]
meta def evalRhoJ : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(rhoJ $c $J) =>
    let inst ← synthInstanceQ q(RhoStarOK $J $c)
    assumeInstancesCommute
    pure (.positive q(@rhoJ_pos $c $J $inst))
  | _, _, _ => throwError "not rhoJ"

theorem rhoJ_le_21_20 : rhoJ cρ J ≤ 21 / 20 :=
  (Predictor.rhoJ_range (RhoStarOK.J_pos (cρ := cρ)) (RhoStarOK.c_nonneg' cρ J)
    (RhoStarOK.c_le_J (J := J))).2

theorem rhoJ_range : 1 ≤ rhoJ cρ J ∧ rhoJ cρ J ≤ 21 / 20 :=
  ⟨rhoJ_ge_one cρ J, rhoJ_le_21_20 cρ J⟩

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Analytic coefficient bound on the wide ellipse, with the constant `54`
(`rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge`, `ρ ≥ 1.04`). -/
theorem rhoJ_coeff_54 {N : ℕ} [RhoStarOK (N + 1) cρ] (hN : 0 < N) {a b M : ℝ} {f : ℂ → V}
    (hab : a < b) (hf : Predictor.AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) (r : Fin (N + 1)) :
    rhoJ cρ (N + 1) ^ (r : ℕ) *
      ‖Predictor.lobattoChebyshevCoefficient N (Predictor.lobattoNodalData hN a b f) r‖ ≤ 54 * M :=
  Predictor.rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab
    (rhoJ_ge_one_four cρ (N + 1)) hf r

/-- Analytic interpolant bound on the wide ellipse with the constant `54 (N+1)`. -/
theorem rhoJ_interp_54 {N : ℕ} [RhoStarOK (N + 1) cρ] (hN : 0 < N) {a b M : ℝ} {f : ℂ → V}
    (hab : a < b) (hf : Predictor.AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) {z : ℂ}
    (hz : z ∈ Predictor.joukowskiFilledEllipse a b (rhoJ cρ (N + 1))) :
    ‖Predictor.lobattoInterpolateC N a b (Predictor.lobattoNodalData hN a b f) z‖ ≤
      (N + 1) * (54 * M) :=
  Predictor.norm_lobattoInterpolateC_le_of_analytic_ge hN hab (rhoJ_ge_one_four cρ (N + 1)) hf hz

end Analytic

end SqrtDiffusion.RhoStar
