import SqrtDiffusion.CurrentUpper.Regularity
import SqrtDiffusion.CurrentUpper.Selector
import SqrtDiffusion.Predictor.NovemberPaperGridScalars
import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! The source regularity exceptional-set theorem at arbitrary admissible
real starting times and lengths, with one fixed native calibration. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

def regularityConstant (cal : SelectorCalibration) : ℝ :=
  16+64*cal.pre.tuning.analytic.amp+SelectedMargins.velCoeff (32*(16+1)) (160*(16+1))

theorem regularityConstant_pos (cal : SelectorCalibration) : 0 < regularityConstant cal := by
  have h := cal.pre.tuning.analytic.amp_pos
  unfold regularityConstant SelectedMargins.velCoeff
  positivity

set_option maxHeartbeats 1400000 in
/-- Literal `lem:regularity`: at every admissible real time and step,
covariance-certified starts fail the exact current regularity predicate
with probability at most `2 exp(-ell/4)`. All scalar schedule gates are
supplied by absolute calibration, not by a caller's regularity assumption. -/
theorem regularity_exception_calibrated (cal : SelectorCalibration) {d : ℕ}
    (hd : 1 ≤ d) {ds ε δ η : ℝ} (hds : 1 ≤ ds) (hdsd : ds ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension d δ prior.support ≤ ds)
    {Dprior : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    {s h : ℝ} (hs : s ≤ -Real.log δ/2) (hh : 0 < h) :
    let p := cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c := p.config d
    c.sigma/(2*c.D) ≤ h → h ≤ c.sigma/max (Real.sqrt c.D) (η*c.D) →
    let lev := 4*c.sigma/h
    (SqrtDiffusion.Channel.outputLaw prior s)
      ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ (32*(16+1))*lev} \
        {z | RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev (regularityConstant cal) z}) ≤
      ENNReal.ofReal (2*Real.exp (-(p.ell d)/4)) := by
  intro p c hlo hhi lev
  classical
  let T := cal.pre.tuning
  let Csp := paperFixedSpacing
  let cPic := paperFixedPicard
  let ell := p.ell d
  let L₁ := ell/Csp
  let D := c.D
  let D' := 4*D
  let P := T.analytic
  let initial := picardSourceStartingSet prior s ((16+1)*D') ((32*(16+1))*lev)
  let τ := min h (1/(P.amp*ell*D'))
  let N := Nat.ceil (cPic*L₁)+1
  let R := picardRetainedStart prior initial s h (1/16) τ (P.amp*ell) ell N
  let good := {z | SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp (16*D)}
  let gate := {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ (32*(16+1))*lev}
  have hsp : 2 ≤ Csp := by norm_num [Csp,paperFixedSpacing]
  have hsp0 : 0 < Csp := by linarith
  have hσ : 0 < p.cSigma := T.sigmaScale_pos
  have hσhalf : p.cSigma ≤ 1/2 := T.sigmaScale_le_half
  have hC : 2 ≤ p.Cstar := by change 2 ≤ cal.Cstar; linarith only [cal.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 hσ hσhalf hC
  have hpic : 0 ≤ cPic := by norm_num [cPic,paperFixedPicard]
  have sizes := p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1 hσ hσhalf
    T.hCJ.le T.hCr.le T.hCm.le (by change 1 ≤ (1:ℝ); exact le_rfl) hsp
    hpic cal.confidence.retained
  have hD : 1 ≤ D := g.dimension
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hD' : 1 ≤ D' := by dsimp [D']; linarith
  have hell : 1 ≤ ell := g.confidence
  have hell0 : 0 < ell := zero_lt_one.trans_le hell
  have hL₁ : 2 ≤ L₁ := by
    obtain ⟨hL,_,_,_,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
    have hdlog : Real.log c.D ≤ cal.Cstar*p.baseLog d := by change Real.log (p.config d).D ≤ p.ell d; exact sizes.bankLog
    exact (cal.confidence.actual_margins hL g.dimension hdlog (by norm_num : 1 ≤ (1:ℝ)) hsp0).1
  have hlog : Real.log (2+D') ≤ (2/Csp)*(Csp*L₁) := by
    have he : Csp*L₁ = ell := by dsimp [L₁]; field_simp
    rw [he]
    exact sizes.retainedLog.trans_eq (by ring)
  have he : Csp*L₁ = ell := by dsimp [L₁]; field_simp
  have heP : paperFixedSpacing*L₁ = ell := he
  have hlev : 1 ≤ lev := by
    have hM : 1 ≤ max (Real.sqrt D) (η*D) := (Real.one_le_sqrt.2 hD).trans (le_max_left _ _)
    have hH : h ≤ c.sigma := hhi.trans (div_le_self g.step.le hM)
    apply (le_div_iff₀ hh).2
    linarith only [hH,g.step]
  have hlevD : lev ≤ 2*D' := by
    apply (div_le_iff₀ hh).2
    have hlow := (div_le_iff₀ (by positivity : 0 < 2*D)).1 hlo
    dsimp [D']
    nlinarith only [hlow]
  have hstep : L₁*h*lev = P.step := by
    have hsigma : p.cSigma = Csp*P.step/4 := rfl
    change (ell/Csp)*h*(4*(p.cSigma/ell)/h) = P.step
    rw [hsigma]
    field_simp [hell0.ne',hsp0.ne',hh.ne']
  have hdim : L₁*h*Real.sqrt D' ≤ P.step := by
    have hM : 0 < max (Real.sqrt D) (η*D) :=
      (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
    have hH := (le_div_iff₀ hM).1 hhi
    have hH' : h*Real.sqrt D ≤ c.sigma :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le).trans hH
    have hsqrt : Real.sqrt D' = 2*Real.sqrt D := by
      dsimp [D']
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
      norm_num
    have hhlev : h*lev = 4*c.sigma := by dsimp [lev]; field_simp
    rw [← hstep,hsqrt]
    have hLpos : 0 ≤ L₁ := by linarith
    calc
      L₁*h*(2*Real.sqrt D) = 2*(L₁*(h*Real.sqrt D)) := by ring
      _ ≤ 2*(L₁*c.sigma) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hH' hLpos) (by norm_num)
      _ ≤ 4*(L₁*c.sigma) := by nlinarith only [mul_nonneg hLpos g.step.le]
      _ = L₁*h*lev := by rw [mul_assoc L₁ h lev,hhlev]; ring
  have hCP : (2/Csp)*Csp+2*SelectedMargins.picardSlackCoeff (1/32) (1/512) ≤ cPic :=
    paper_fixed_predictor_margins.2.1
  have hretained : ∀ z ∈ R, z ∈ good → RegularPoint prior (s:=s) hDprior hm hh ell D lev (regularityConstant cal) z := by
    intro z hz hgood
    have hz' : z ∈ picardRetainedStart prior initial s h (1/16)
        (min h (1/(P.amp*(Csp*L₁)*D'))) (P.amp*(Csp*L₁)) (Csp*L₁)
        (Nat.ceil (cPic*L₁)+1) := by simpa only [he] using hz
    have hp2 := exactFlowP2_of_retainedSourceStart_paper_schedule prior hDprior hm s z P
      hh (by norm_num : (0:ℝ)<1/16) (by norm_num : (1/16:ℝ)≤1/16)
      hlev hlevD hD' (by norm_num) (by norm_num : (1:ℝ)≤16+1)
      (by norm_num : (0:ℝ)≤1/512) (by norm_num : (1/512:ℝ)≤1/360)
      (by linarith : 1 ≤ L₁) hsp0 (by rw [he]; exact hell) hstep hdim hlog hCP hz'
    have hsmooth := contDiffOn_exactCenteredDisplacement_of_retainedSourceStart prior (s:=s) hDprior hm z P
      hh (by norm_num : (0:ℝ)<1/16) (by norm_num : (1/16:ℝ)≤1/16)
      hlev hlevD hD' (by norm_num) (by norm_num : (1:ℝ)≤16+1)
      (by norm_num : (0:ℝ)≤1/512) (by norm_num : (1/512:ℝ)≤1/360)
      (by linarith : 1 ≤ L₁) hsp0 (by rw [he]; exact hell) hstep hdim hlog hCP hz'
    have hp2' : ExactFlowP2 prior (s:=s) hDprior hm hh z (1/16)
        (min h (1/(P.amp*ell*(4*D)))) ((1/512)*Real.sqrt lev)
        (SelectedMargins.velCoeff (32*(16+1)) (160*(16+1))*lev) := by
      simpa only [heP,D'] using hp2
    apply regular_of_exactFlowP2 prior hDprior hm hh hell0 hD0 (by linarith only [hlev])
      (by norm_num : (0:ℝ)<1/16) P.amp_pos (by norm_num : (0:ℝ)≤1/512)
      (by norm_num : (1/512:ℝ)≤1) ?_ ?_ ?_ z hgood hsmooth hp2'
    · have ha := P.amp_pos
      dsimp [regularityConstant,SelectedMargins.velCoeff]
      norm_num
      linarith only [ha]
    · dsimp [regularityConstant,P,T,SelectedMargins.velCoeff]
      norm_num
      linarith only [P.amp_pos]
    · apply mul_le_mul_of_nonneg_right _ (by linarith only [hlev])
      dsimp [regularityConstant,P,T]; have ha := cal.pre.tuning.analytic.amp_pos; linarith
  have hsourceGood : gate ∩ good ⊆ initial := by
    intro z hz
    exact ⟨hz.2.trans (Real.exp_le_exp.2 (by dsimp [D']; linarith only [hD])),hz.1⟩
  have hinit : ∀ z ∈ initial, PicardStartingCaps prior s z (1/32)
      ((32*(16+1))*D') ((32*(16+1))*lev) ((160*(16+1))*D') := by
    intro z hz
    simpa only [mul_assoc] using picardStartingCaps_on_sourceStartingSet prior s
      (by nlinarith only [hD'] : 1 ≤ (16+1)*D') z hz
  have hpic := measure_picardRetainedStart_exception_of_confidence_schedule prior initial
    (measurableSet_picardSourceStartingSet prior s _ _) s h (1/16) L₁ 1 N
    (SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment prior hm) P hh
    (by norm_num : (0:ℝ)<1/16) (by norm_num : (1/16:ℝ)≤1/16) hlev hlevD hD'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0:ℝ)≤1/512)
    (by norm_num : (1/512:ℝ)≤1/360) (by norm_num) (by norm_num : (0:ℝ)<1/32)
    (by norm_num : (1:ℝ)≤1) (by linarith : 1 ≤ L₁)
    (by simpa only [one_mul] using hstep) (by simpa only [one_mul] using hdim)
    (by simpa only [one_mul] using hlog) (kbar:=32*(16+1)) (by norm_num) (by norm_num)
    (by simpa only [show (32*(16+1):ℝ)=544 by norm_num] using paper_fixed_predictor_margins.1) hinit
  have hpic' : (SqrtDiffusion.Channel.outputLaw prior s) (initial \ R) ≤
      ENNReal.ofReal (Real.exp (-ell/4)) := by
    have hbound := round_dim_rate_le_exp_ennreal hD' (by linarith : 1 ≤ L₁)
      (by norm_num : (0:ℝ)≤cPic) (by convert sizes.retainedLog using 1)
      (by norm_num [Csp,cPic,paperFixedSpacing,paperFixedPicard] : 4*(cPic+5) ≤ Csp)
    have hpic0 : (SqrtDiffusion.Channel.outputLaw prior s) (initial \ R) ≤
        (N:ℝ≥0∞)*ENNReal.ofReal D'*ENNReal.ofReal (Real.exp (-ell/2)) := by
      simpa only [one_mul,heP,R,τ] using hpic
    have hb0 : (N:ℝ≥0∞)*ENNReal.ofReal D'*ENNReal.ofReal (Real.exp (-ell/2)) ≤
        ENNReal.ofReal (Real.exp (-ell/4)) := by simpa only [he] using hbound
    exact hpic0.trans hb0
  have hgood : (SqrtDiffusion.Channel.outputLaw prior s) goodᶜ ≤ ENNReal.ofReal (Real.exp (-ell)) := by
    have ht := posterior_typical_good_tail prior hδ hs (ell:=ell) (zero_le_one.trans hell)
    have hsub : goodᶜ ⊆ {z | Real.exp (16*(SqrtDiffusion.Channel.intrinsicDimension
        (Fintype.card (Fin d)) δ prior.support+ell)) <
          SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z} := by
      intro z hz
      have hhg : Real.exp (16*D) < SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z := by
        simpa only [good,mem_compl_iff,mem_ofPred_eq,not_le] using hz
      apply lt_of_le_of_lt _ hhg
      apply Real.exp_le_exp.2
      dsimp [D,c,Parameters.config]
      change 16*(SqrtDiffusion.Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support+ell) ≤ 16*(ds+ell)
      simp only [Fintype.card_fin]
      nlinarith only [hIntr]
    have hr := ENNReal.ofReal_le_ofReal ht
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hr
    exact (measure_mono hsub).trans hr
  have hsub : gate \ {z | RegularPoint prior (s:=s) hDprior hm hh ell D lev (regularityConstant cal) z} ⊆
      goodᶜ ∪ (initial \ R) := by
    intro z hz
    by_cases hg : z ∈ good
    · exact Or.inr ⟨hsourceGood ⟨hz.1,hg⟩,fun hr => hz.2 (hretained z hr hg)⟩
    · exact Or.inl hg
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hgood hpic').trans ?_))
  have he0 := zero_le_one.trans hell
  have hexp : Real.exp (-ell) ≤ Real.exp (-ell/4) := Real.exp_le_exp.2 (by linarith)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end SqrtDiffusion.CurrentUpper
