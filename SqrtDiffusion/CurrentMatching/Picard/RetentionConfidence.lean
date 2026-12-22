import SqrtDiffusion.CurrentMatching.Picard.CalibratedRetention

/-! The already installed confidence absorbs the absolute transport
prefactor. No later increase of confidence or change of mesh is needed. -/
noncomputable section
open Real MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

theorem exclusion_prefactor_bound : exclusionConstant+1≤exp 6000000 := by
  have hE : 1≤exp (5000003:ℝ):=one_le_exp (by norm_num)
  have h487 : (487:ℝ)≤exp 487:=by linarith [add_one_le_exp (487:ℝ)]
  have hId : exclusionConstant=486*exp 5000003 := by
    unfold exclusionConstant transportConstant
    rw [show (5000003:ℝ)=5000000+3 by norm_num,exp_add]
    ring
  rw [hId]
  calc
    _≤487*exp 5000003 := by nlinarith
    _≤exp 487*exp 5000003 := mul_le_mul_of_nonneg_right h487 (exp_nonneg _)
    _=exp 5000490 := by rw [← exp_add]; norm_num
    _≤_ := exp_le_exp.2 (by norm_num)

theorem installed_confidence_large (cal : SelectorCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ η : ℝ} (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    12000000≤p.ell d := by
  intro p
  obtain ⟨hBase,_,_,_,_,_,_,_⟩:=p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have hC : 0≤p.Cstar := by change 0≤cal.Cstar; linarith only [cal.confidence.large]
  have H:=mul_le_mul_of_nonneg_left hBase hC
  have hRet : 96*paperFixedSpacing^2≤p.Cstar:=cal.confidence.retained
  change p.Cstar*(1/2)≤p.ell d at H
  norm_num [paperFixedSpacing] at hRet
  linarith

set_option maxHeartbeats 1600000 in
theorem calibrated_retained_exclusion_small (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hs : s≤-log δ/2) (hh : 0<h) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    let pp:=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d)
    let κ:=paperFixedSpacing*p.ell d
    let τ:=min h (1/(pp*c.D))
    let L:=4*c.sigma/h
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    (SqrtDiffusion.Channel.outputLaw prior s)
      ({z | sqrt (SqrtDiffusion.Posterior.frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\
        picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
          (Nat.ceil (paperFixedPicard*p.ell d)+1))≤ENNReal.ofReal (exp (-(p.ell d)/2)) := by
  intro p c pp κ τ L hLower hUpper
  apply (calibrated_retained_exclusion cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve prior
    hIntr hDprior hm hs hh hLower hUpper).trans
  apply ENNReal.ofReal_le_ofReal
  have hell:=installed_confidence_large cal hd hε hε1 hδ hδ1 hη hη1 (ds:=ds)
  calc
    _≤exp 6000000*exp (-(p.ell d)) := mul_le_mul_of_nonneg_right exclusion_prefactor_bound (exp_nonneg _)
    _=exp (6000000-p.ell d) := by rw [← exp_add]; congr 1
    _≤_ := exp_le_exp.2 (by linarith)

end SqrtDiffusion.CurrentMatching.Picard
