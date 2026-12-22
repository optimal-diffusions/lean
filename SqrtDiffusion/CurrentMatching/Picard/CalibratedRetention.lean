import SqrtDiffusion.CurrentMatching.Picard.Calibrated
import SqrtDiffusion.CurrentMatching.Picard.ExclusionRate
import SqrtDiffusion.CurrentMatching.Picard.RetainedRegularity

/-! Source finite exclusion and regularity use one current installed table,
one p=amp*Csp*ell, gamma=1/48, and its literal tau=min(h,1/(pD)). -/
noncomputable section
open Real MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

set_option maxHeartbeats 1200000 in
theorem calibrated_logarithms (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    2≤p.ell d ∧ log (p.config d).D≤p.ell d ∧ log (2+(p.config d).D)≤2*p.ell d := by
  intro p
  let T:=cal.pre.tuning
  have hC : 2≤p.Cstar := by change 2≤cal.Cstar; linarith only [cal.confidence.large]
  have g:=p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have sizes:=p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1
    T.sigmaScale_pos T.sigmaScale_le_half T.hCJ.le T.hCr.le T.hCm.le (by change (1:ℝ)≤1; rfl)
    (by norm_num [paperFixedSpacing] : 2≤paperFixedSpacing) (by norm_num : (0:ℝ)≤paperFixedPicard)
    cal.confidence.retained
  have hell : 2≤p.ell d := by
    obtain ⟨hBase,_,_,_,_,_,_,_⟩:=p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
    have H:=mul_le_mul_of_nonneg_left hBase (show 0≤p.Cstar by linarith)
    have hLarge : 64≤p.Cstar := cal.confidence.large
    change p.Cstar*(1/2)≤p.ell d at H
    linarith
  refine ⟨hell,sizes.bankLog,?_⟩
  have H:=installed_log_gate g.dimension hell sizes.bankLog
  convert H using 1; norm_num [paperFixedSpacing]; ring

set_option maxHeartbeats 1200000 in
theorem calibrated_retained_regular (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior) (hh : 0<h) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    let pp:=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d)
    let κ:=paperFixedSpacing*p.ell d
    let τ:=min h (1/(pp*c.D))
    let L:=4*c.sigma/h
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    ∀ z∈picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
        (Nat.ceil (paperFixedPicard*p.ell d)+1),
      RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D L
        (sourceRegularityCoefficient cal.pre.tuning.analytic.amp) z := by
  intro p c pp κ τ L hLower hUpper z hz
  have hLogs:=calibrated_logarithms cal hd hds hdsd hε hε1 hδ hδ1 hη hη1
  obtain ⟨P,hPD,hPL,hPh,hPγ,hPp,hPκ,hPτ,hPA,hPLreserve,hPDreserve⟩:=
    calibrated_parameters cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve hh
      (by norm_num : (0:ℝ)<1/48) (by norm_num : (1/48:ℝ)≤1/16) hLower hUpper
  have hTau : P.τ=τ := by rw [hPτ,hPp,hPD]
  have hzP : z∈retainedSet prior P s (Nat.ceil (16*p.ell d)+1) := by
    simpa only [retainedSet,hPD,hPL,hPh,hPγ,hTau,hPp,hPκ,paperFixedPicard] using hz
  have H:=retained_regular prior P s hPLreserve hPDreserve (by linarith [hLogs.1])
    cal.pre.tuning.analytic.amp_pos (by rw [hPD]; exact hLogs.2.2) hPp (by simpa only [hPh] using hPτ) hPγ hDprior hm hzP
  simpa only [hPD,hPL,hPh] using H

set_option maxHeartbeats 1600000 in
theorem calibrated_retained_exclusion (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior s h : ℝ} (_hDprior : 0≤Dprior)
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
      ({z | sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\
        picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
          (Nat.ceil (paperFixedPicard*p.ell d)+1))≤
      ENNReal.ofReal ((exclusionConstant+1)*exp (-(p.ell d))) := by
  intro p c pp κ τ L hLower hUpper
  classical
  have hLogs:=calibrated_logarithms cal hd hds hdsd hε hε1 hδ hδ1 hη hη1
  obtain ⟨P,hPD,hPL,hPh,hPγ,hPp,hPκ,hPτ,hPA,hPLreserve,hPDreserve⟩:=
    calibrated_parameters cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve hh
      (by norm_num : (0:ℝ)<1/48) (by norm_num : (1/48:ℝ)≤1/16) hLower hUpper
  have hTau : P.τ=τ := by rw [hPτ,hPp,hPD]
  have hEx:=retained_exclusion_rate prior P s (SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment prior hm)
    hPA.le hPLreserve hPDreserve (by rw [hPτ]; exact min_le_right _ _)
    (by linarith [hLogs.1]) (by rw [hPD]; exact hLogs.2.1) hPκ
  let R:=picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
    (Nat.ceil (paperFixedPicard*p.ell d)+1)
  have hEx' : (SqrtDiffusion.Channel.outputLaw prior s) (initialSet prior s c.D 128 L\R)≤
      ENNReal.ofReal (exclusionConstant*exp (-(p.ell d))) := by
    simpa only [retainedSet,hPD,hPL,hPh,hPγ,hTau,hPp,hPκ,paperFixedPicard] using hEx
  let good:=goodStartingSet prior s c.D
  have hGood : (SqrtDiffusion.Channel.outputLaw prior s) goodᶜ≤ENNReal.ofReal (exp (-(p.ell d))) := by
    have ht:=posterior_typical_good_tail prior hδ hs (ell:=p.ell d) (by linarith [hLogs.1])
    have hSub : goodᶜ⊆{z | exp (16*(SqrtDiffusion.Channel.intrinsicDimension
        (Fintype.card (Fin d)) δ prior.support+p.ell d))<SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z} := by
      intro z hz
      have H : exp (16*c.D)<SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z := by
        simpa only [good,goodStartingSet,mem_compl_iff,mem_ofPred_eq,not_le] using hz
      apply lt_of_le_of_lt _ H
      apply exp_le_exp.2
      change 16*(SqrtDiffusion.Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support+p.ell d)≤16*(ds+p.ell d)
      simp only [Fintype.card_fin]
      nlinarith only [hIntr]
    have hr:=ENNReal.ofReal_le_ofReal ht
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hr
    exact (measure_mono hSub).trans hr
  have hSub : {z | sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤128*L}\R⊆
      goodᶜ∪(initialSet prior s c.D 128 L\R) := by
    intro z hz
    by_cases hg : z∈good
    · exact Or.inr ⟨⟨hz.1,hg⟩,hz.2⟩
    · exact Or.inl hg
  apply (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hGood hEx').trans ?_))
  rw [← ENNReal.ofReal_add (exp_nonneg _) (mul_nonneg exclusionConstant_pos.le (exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end SqrtDiffusion.CurrentMatching.Picard
