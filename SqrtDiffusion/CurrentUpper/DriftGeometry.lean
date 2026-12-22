import SqrtDiffusion.CurrentUpper.DriftRegularPoint

/-! Source-only numeric geometry reused by the clipping and endpoint steps. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion

theorem source_drift_geometry (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ eta h : ℝ} (hds : 1≤ds) (hε : 0<ε) (hε1 : ε≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1) (hh : 0<h) :
    let T:=S.source.source.source.tuning
    let p:=sourceProblemParameters S.source ds ε δ eta
    let c:=p.config d
    let lev:=4*c.sigma/h
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (eta*c.D) →
    1≤c.D ∧ 4≤p.ell d ∧ 0<c.sigma ∧ c.sigma*p.ell d=T.sigmaScale ∧
      c.sigma≤T.sigmaScale ∧ h≤1/8 ∧ 1≤lev ∧ lev≤8*c.D := by
  intro T p c lev hlo hhi
  have g:=p.gridSetup hd hds heta heta1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half
    (by change 2≤S.source.source.Cstar; linarith only [S.source.source.confidence.large])
  have hell0 : 0<p.ell d:=zero_lt_one.trans_le g.confidence
  have hσell : c.sigma*p.ell d=T.sigmaScale := by
    change (T.sigmaScale/(p.ell d))*(p.ell d)=T.sigmaScale
    field_simp [hell0.ne']
  have hell : 4≤p.ell d := by
    have hb:=(p.literal_log_geometry hd heta heta1 hδ hδ1 hε hε1).1
    have hC : 64≤p.Cstar:=S.source.source.confidence.large
    have H:=mul_le_mul hC hb (by norm_num : (0:ℝ)≤1/2) (by linarith only [hC] : 0≤p.Cstar)
    change 4≤p.Cstar*p.baseLog d
    linarith only [H]
  have hσc : c.sigma≤T.sigmaScale := by
    rw [← hσell]
    exact le_mul_of_one_le_right g.step.le g.confidence
  have hpars:=source_probability_scalar_margins T.hca T.analytic.amp_pos g.step g.dimension
    heta heta1 hh g.confidence hσell S.source.reserve hlo hhi
  dsimp only at hpars
  have hCreg:=(sourceRegularityCoefficient_bounds T.analytic.amp_pos).1
  have hCcov : 1≤regularTubeConstant (sourceRegularityCoefficient T.analytic.amp):=
    (by nlinarith only [hCreg] : 1≤16*sourceRegularityCoefficient T.analytic.amp).trans (le_max_right _ _)
  have hcoeff : c.sigma≤1/(184*regularTubeConstant (sourceRegularityCoefficient T.analytic.amp)):=
    hσc.trans (S.source.physical.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hroot : 1≤Real.sqrt c.D:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt g.dimension
  have hmax : 0<max (Real.sqrt c.D) (eta*c.D):=
    (zero_lt_one.trans_le hroot).trans_le (le_max_left _ _)
  have hhσ : h≤c.sigma := by
    have H:=(le_div_iff₀ hmax).mp hhi
    have H':=mul_le_mul_of_nonneg_left (hroot.trans (le_max_left (Real.sqrt c.D) (eta*c.D))) hh.le
    nlinarith only [H,H']
  have hh8 : h≤1/8 := by
    have H:=(le_div_iff₀ (show 0<184*regularTubeConstant (sourceRegularityCoefficient T.analytic.amp) by positivity)).mp hcoeff
    have H':=mul_le_mul_of_nonneg_left hCcov g.step.le
    nlinarith only [H,H',hhσ]
  exact ⟨g.dimension,hell,g.step,hσell,hσc,hh8,hpars.2.1,hpars.2.2.1⟩

end SqrtDiffusion.CurrentUpper
