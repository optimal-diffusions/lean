import SqrtDiffusion.CurrentUpper.DriftAtPoint
import SqrtDiffusion.CurrentUpper.SourceQueryLaws

/-! Current regularity and the fixed calibration discharge every posterior
and numerical gate in the sharp corrector drift estimate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Algorithm.Digestion
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_regular_residual (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ eta : ℝ} (hds : 1≤ds) (hε : 0<ε) (hε1 : ε≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z : EuclideanSpace ℝ (Fin d)) :
    let p:=sourceProblemParameters S.source ds ε δ eta
    let c:=p.config d
    let lev:=4*c.sigma/h
    let eps:=Real.sqrt (eta*lev)
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (eta*c.D) →
    RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev
      (sourceRegularityCoefficient S.source.source.source.tuning.analytic.amp) z →
    ∀ {tau : ℝ},0<tau → tau≤h → ∀ x cache vel : EuclideanSpace ℝ (Fin d),
      ‖x-exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z (lag eta tau)‖≤h*eps →
      ‖Channel.posteriorMean prior (s+lag eta tau) x-Real.exp (lag eta tau) • cache‖≤3*Real.sqrt lev →
      (1-eta)*‖Channel.posteriorMean prior (s+lag eta tau) x-vel‖≤eps →
      MemLp (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal (p.ell d))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
        lpNorm (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal (p.ell d))
          (stdGaussian (EuclideanSpace ℝ (Fin d)))≤16*eps := by
  intro p c lev eps hlo hhi hz tau ht0 hth x cache vel hpos hmean hdefect
  let T:=S.source.source.source.tuning
  have g:=p.gridSetup hd hds heta heta1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half
    (by change 2≤S.source.source.Cstar; linarith only [S.source.source.confidence.large])
  have hell0 : 0<p.ell d:=zero_lt_one.trans_le g.confidence
  have hσell : c.sigma*p.ell d=T.sigmaScale := by
    change (T.sigmaScale/(p.ell d))*(p.ell d)=T.sigmaScale
    field_simp [hell0.ne']
  have hell : 2≤p.ell d := by
    have hb:=(p.literal_log_geometry hd heta heta1 hδ hδ1 hε hε1).1
    have hC : 64≤p.Cstar:=S.source.source.confidence.large
    have H:=mul_le_mul hC hb (by norm_num : (0:ℝ)≤1/2) (by linarith only [hC] : 0≤p.Cstar)
    change 2≤p.Cstar*p.baseLog d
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
  have hlag : lag eta tau∈Icc (0:ℝ) h := by
    unfold lag
    constructor
    · exact mul_nonneg (sub_nonneg.mpr heta1) ht0.le
    · have H:=mul_le_mul_of_nonneg_right (by linarith only [heta] : 1-eta≤1) ht0.le
      nlinarith only [H,hth]
  have hnear:=(near_regular_flow S.source.source S.source.physical hd hds hε hε1 hδ hδ1
    heta heta1 prior hDprior hm hh z hhi hz).1 (lag eta tau) hlag
  have hpost:=hnear.moment x hpos
  exact calibrated_referenceResidual prior T.hca T.analytic.amp_pos g.step g.dimension heta heta1
    hh hh8 hell hσell S.reserve hhi hpars.2.1 hpars.2.2.1 ht0 hth x cache vel
    hpost.1 hpost.2 (hnear.covariance x hpos) hmean hdefect

end SqrtDiffusion.CurrentUpper
