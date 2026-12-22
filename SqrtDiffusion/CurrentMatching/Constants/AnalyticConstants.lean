import SqrtDiffusion.CurrentMatching.Constants.InstalledPicard

/-! The numerical analytic and mesh constants in the common witness have
the manuscript's required sizes, before the physical step is installed. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath

theorem CommonCalibration.amp_large (S : CommonCalibration) :
    5120≤S.tuning.source.tuning.analytic.amp := by
  let T := S.tuning.source.tuning
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hLog : Real.log (2+(0:ℝ))≤(2/paperFixedSpacing)*paperFixedSpacing := by
    rw [div_mul_cancel₀ _ hsp.ne']
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num only [add_zero] at *
    linarith only [H]
  have H := (T.analytic.high_moment (ℓ:=paperFixedSpacing) (D:=0)
    (by norm_num [paperFixedSpacing]) hLog).2.2.1
  have H' := (div_le_iff₀ (mul_pos T.analytic.amp_pos hsp)).mp H
  norm_num [paperFixedSpacing] at H'
  change 5120≤T.analytic.amp
  linarith only [H']

theorem CommonCalibration.mesh_large (S : CommonCalibration) :
    2≤S.tuning.source.tuning.Cm ∧
      4*sourceRegularityCoefficient S.tuning.source.tuning.analytic.amp≤S.tuning.source.tuning.Cm := by
  have H := S.tuning.source.cmreg
  have HC := (sourceRegularityCoefficient_bounds S.tuning.source.tuning.analytic.amp_pos).1
  exact ⟨by linarith only [H,HC],H⟩

theorem CommonCalibration.admissible_parameters (S : CommonCalibration)
    (d : ℕ) (ds ε δ η h : ℝ)
    (he : 1≤(S.parameters ds ε δ η).ell d)
    (hD : 1≤(S.config d ds ε δ η).D)
    (hlo : let c:=S.config d ds ε δ η; c.sigma/(2*c.D)≤h)
    (hhi : let c:=S.config d ds ε δ η; h≤c.sigma/max (Real.sqrt c.D) (η*c.D)) :
    let c:=S.config d ds ε δ η
    let scale:=S.tuning.source.tuning.sigmaScale
    c.ell*h*(4*c.sigma/h)=4*scale ∧
      c.ell*h*Real.sqrt c.D≤scale ∧ c.ell*η*h*c.D≤scale ∧
      4*Real.sqrt c.D≤4*c.sigma/h ∧ 4*c.sigma/h≤8*c.D := by
  intro c scale
  have hσ : 0<c.sigma := div_pos S.tuning.source.tuning.sigmaScale_pos
    (zero_lt_one.trans_le he)
  have H := admissible_parameter_margins (ell:=c.ell) hσ (zero_lt_one.trans_le hD)
    (zero_le_one.trans he) hlo hhi
  have hscale : c.sigma*c.ell=scale := div_mul_cancel₀ _ (zero_lt_one.trans_le he).ne'
  simpa only [mul_assoc, hscale] using H

end SqrtDiffusion.CurrentMatching.Constants
