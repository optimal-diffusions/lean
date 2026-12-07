import SqrtDiffusion.Predictor.HullGeometry
import SqrtDiffusion.Predictor.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Genuine complex exponential denominators on the full original panel ellipse

The lower bound uses the complex exponential Taylor remainder. The open
nonvanishing domain excludes the starting time; no removable singularity is claimed.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Predictor
variable (cρ : ℝ)
open Set

/-- The literal full filled panel has all denominator bounds and lies in an open domain. -/
theorem complexTimeDenominator_on_panel {J : ℕ} [RhoStarOK J cρ] (s : ℝ) {h : ℝ} (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖u-(s:ℂ)‖≤1/2 ∧ 0<(u-(s:ℂ)).re ∧ u∈complexExpDenominatorDomain s ∧
      ‖Complex.exp (u-(s:ℂ))‖≤2 ∧ ‖(Complex.exp (u-(s:ℂ)))⁻¹‖≤2 ∧
      ‖u-(s:ℂ)‖/2≤‖Complex.exp (u-(s:ℂ))-1‖ ∧
      ‖Complex.exp (u-(s:ℂ))-1‖≤2*‖u-(s:ℂ)‖ ∧
      ‖Complex.exp (u-(s:ℂ))/(Complex.exp (u-(s:ℂ))-1)‖≤4/‖u-(s:ℂ)‖ := by
  obtain ⟨w,hw,_,_,_,hre,_,hd,_⟩ := panel_displacement s hh
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hs : ‖u-(s:ℂ)‖≤1/2 := by linarith [Real.log_two_lt_d9]
  have hr : 0<(u-(s:ℂ)).re := by linarith
  have hn : 0<‖u-(s:ℂ)‖ := lt_of_lt_of_le hr (Complex.re_le_norm _)
  exact ⟨hs,hr,complexExpDenominatorDomain_of_re_pos hr,norm_complexExp_le_two hs,
    norm_complexExp_inv_le_two hs,norm_complexExp_sub_one_lower hs,
    Complex.norm_exp_sub_one_le (hs.trans (by norm_num)),norm_complexExp_div_sub_one_le hs hn⟩

end SqrtDiffusion.RhoStar
