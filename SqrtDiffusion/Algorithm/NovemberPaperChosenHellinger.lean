import SqrtDiffusion.Algorithm.NovemberPaperLiteralOutput
import SqrtDiffusion.Algorithm.NovemberPaperReadyFromActualGood
import SqrtDiffusion.Algorithm.NovemberPaperRoundedReadyCommon
import SqrtDiffusion.Algorithm.NovemberPaperActualCapCharge
import SqrtDiffusion.Algorithm.NovemberIndependentPaperHsiteEndpoint
import SqrtDiffusion.Algorithm.NovemberPaperSelectorExceptionLedger
import SqrtDiffusion.Algorithm.NovemberPaperConfidencePackage
import SqrtDiffusion.Algorithm.NovemberPaperLiteralMesh

/-! Assembly at the literal manuscript clocks. The only setup inputs are
the fixed parameter family and its checked uniform mesh calibration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.November
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
local instance mainAssemblyDecidableAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 900000 in
theorem paper_exact_hellinger_of_predata (B : PaperUniversalPredata) (X : PaperPhysicalInput d)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hintr : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds)
    (score : ℝ → V → V) (hscore : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) :
    let CB := deterministicScoreBase 1 B.schedule.source.step*B.C*
      ((paperPredictorCubic B.CJ B.Cr B.Cm+1)+B.C)*(3+1/Real.log 2)
    squaredHellinger (gaussianVarianceTarget prior X.δ) (X.algorithmOutput B score hscore) ≤
      38*X.ξ^2+(20*CB+128)*X.L^6/X.η*(εsc^2) := by
  intro CB
  let C := B.C
  let P := B.schedule
  let ds := X.ds
  let η := X.η
  let δ := X.δ
  let ξ := X.ξ
  let cs := (1:ℝ)
  let c := (1:ℝ)
  let rate := (1:ℝ)
  let floor := (1:ℝ)
  let Cq := (1:ℝ)
  let CBank := paperFixedBank
  let CPic := paperFixedPicard
  let Csp := paperFixedSpacing
  let amp := (1/512:ℝ)
  let γ := (1/16:ℝ)
  let cj := (1/16:ℝ)
  let cr := (1:ℝ)
  let ca := B.ca
  let a := X.a
  let b := X.b
  let L := X.L
  let U := X.T
  let D := X.D
  let x := X.k B
  let ch := P.source.step
  let κ := 16+C
  let σ := X.σ B
  let N := X.N B
  let J := X.J B
  let q := X.q B
  let m := X.m B
  let Jp := X.Jp B
  let r := X.r B
  let hf := X.hf B
  let oracle := Function.uncurry (Oracle.normalizedField score)
  let ε := X.ε B
  let rad := X.radius B
  let F := X.plan B score
  let pick := X.selector B score
  let predict := recordPredictorTape (ι := Fin d) (N := N) (J := J)
    («V» := Fin (fullHorizonPaidCount m Jp) → V)
  let M := X.M B
  let pad := X.pad B
  have h512 : 512 ≤ C := B.C_large
  have hd := X.ambient
  have hds : 1≤ds := X.intrinsicOne
  have hdsd : ds≤(d:ℝ) := X.intrinsicAmbient
  have hη : 0<η := X.etaPos
  have hη1 : η≤1 := X.etaLe
  have hδ : 0<δ := X.deltaPos
  have hδ1 : δ≤1 := X.deltaLe
  have hξ : 0<ξ := X.xiPos
  have hξ4 : ξ<1/4 := X.xiLt
  have hab := X.a_lt_b B
  have hN := X.N_pos B
  obtain ⟨hr0,hJp,hmP,hr,hStencil,hJcut,hRcut,_⟩ := B.mesh hη hη1
  obtain ⟨hsp,hCP,_,hCR,hStartup⟩ := paper_fixed_predictor_margins
  have hsp1 : 1≤Csp := by norm_num [Csp,paperFixedSpacing]
  have hQ : 1≤Cq := le_rfl
  have hc : 0<c := by norm_num [c]
  have hcs : 0<cs := by norm_num [cs]
  have ha : 0≤amp := by norm_num [amp]
  have haf : amp≤1/360 := by norm_num [amp]
  have hγ : 0<γ := by norm_num [γ]
  have hγs : γ≤1/16 := le_rfl
  have hcj : 0≤cj := by norm_num [cj]
  have hrate : 0<rate := by norm_num [rate]
  have hflo : 0≤floor := by norm_num [floor]
  have hC : 1 ≤ C := by linarith only [h512]
  have hd1 : 1 ≤ (d:ℝ) := by linarith only [hd]
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have hch := P.source.step_pos
  have hp := P.localMargins
  have hch2 : ch ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right hC hch.le
    linarith only [hh,P.capStep,show (1/16200000:ℝ)^2 < 1/2 by norm_num]
  have hGeom := paper_log_scales hd hds hdsd hη hη1 hδ hδ1 hξ hξ4.le hC hch hp.step_one
  have hU' : (1/2)*Real.log ((d:ℝ)/(δ*ξ^2)) = U := by
    dsimp only [U,PaperPhysicalInput.T,paperQueryHorizon]; ring
  rw [hU'] at hGeom
  obtain ⟨hL2,hU1,hUL,hD,hx1,hLog,hσ,hCount⟩ := hGeom
  have hL : 1 ≤ L := by change 2<L at hL2; linarith only [hL2]
  have hU : 0 < U := zero_lt_one.trans hU1
  have hSpan : b-a=U := X.time_width
  have hx2 : 2 ≤ x := by
    have h := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hL)
    change 2<L at hL2
    change 2≤C*L
    linarith only [hL2,h]
  have hTime := paper_visit_clock_tail_from_inputs hd1 hδ hδ1 hη hη1 hξ hξ4
  have hdE : (d:ℝ)≤Real.exp L := hTime.2.2.2.1
  have hD2 : D ≤ 2*Real.exp L := by
    have hLe : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
    change ds+L ≤ 2*Real.exp L
    linarith only [hLe,hdsd,hdE]
  have hsp0 : 0 < Csp := zero_lt_one.trans_le hsp1
  have hℓ : 1 ≤ Csp*x := one_le_mul_of_one_le_of_one_le hsp1 hx1
  have hlog' : Real.log (2+D) ≤ (2/Csp)*(Csp*x) := by
    have hxx := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hL)
    have hEq : (2/Csp)*(Csp*x)=2*x := by field_simp
    rw [hEq]
    change Real.log (2+D) ≤ 2*L at hLog
    have hLx : L ≤ x := by
      simpa only [one_mul, x, PaperPhysicalInput.k] using hxx
    linarith only [hLog,hLx]
  have hFloor := P.selectorFloor hL hη (zero_lt_one.trans_le hD) hd1 hdsd
    (Real.sqrt_pos.mpr hδ) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ1)
    hξ (by linarith only [hξ4]) rfl
  have hBankLarge : 2*CBank*96^2/rate^2 ≤ C := B.bankLarge
  have hPick : Measurable pick := X.selector_measurable B score hscore
  have hPredict := measurable_recordPredictorTape (ι := Fin d) (N := N) (J := J)
    («V» := Fin (fullHorizonPaidCount m Jp) → V)
  let μ := probeLaw (ι := Fin d) q
  let ν := predictorTapeLaw (ι := Fin d) m Jp
  let tape := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let Dr := seededRound pick predict
  have hDr := measurable_seededRound pick predict hPick hPredict
  let R := candidateRetainedSet (N := N) (J := J) prior a b D κ (32*κ) σ γ
    (P.source.amp*(Csp*x)) (Csp*x) (Nat.ceil (CPic*x))
  let e := fun j : Level J => Real.sqrt (η*(4*σ/step hf j.val))
  let PG := gridPredictorTapeGood (N := N) (J := J) (Jp := Jp) prior a b η ca hmP hr oracle
      (fun _ j => e j/1024) (fun _ j => e j/256) (fun _ j => ENNReal.ofReal ((e j/256)^2))
  let Good := goodAtAdmissibleOnly (retainedPredictorGood R
    (fun s j => if Allowed N J s.val j.val then PG s j else univ))
  let badB := selectorBankBad (N := N) (J := J) (q := q) prior a b (cs*η) σ oracle
  let phys := analyticPanelGridLaw prior hd0.le hmom hη.le hab.le N
  let xn := min M N
  let BB := ξ^2+CB*L^6/η*(εsc^2)
  have hMSEN : ∀ t∈Icc a b, (∫⁻ z,learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t)
      ≤ ENNReal.ofReal (εsc^2) := by
    intro t ht
    exact (Oracle.normalized_score_error_lintegral prior score t).le.trans (hraw t ht)
  have hBoundC : 0 ≤ CB := by
    dsimp only [CB,deterministicScoreBase,paperPredictorCubic]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hj := B.J_pos
    have hrp := B.r_pos
    have hm := B.m_pos
    have hCp : 0 < B.C := zero_lt_one.trans_le hC
    positivity
  have hBB : 0 ≤ BB := by dsimp only [BB]; positivity
  have hCook := paper_chosen_predata_hsite B hd hds hdsd hη hη1 hδ hδ1 hξ hξ4
    prior hmom hintr score hscore hraw pad xn
  have hG : ∀ s j,MeasurableSet (Good s j) := hCook.1
  have hRa := paper_ready_rates_of_common_local_margins hU hSpan hD hη hη1 hch hC hL hp hCount
  have hReady : ∀ k : Addr N J,k.1.val < N → ∀ z ∈ Good k.1 k.2,
      admissible k.1 k.2 ∧ F.Ready prior a b η ε (2+x) k z := by
    intro k _ z hz
    apply paper_ready_from_actual_retained_good prior hd0.le hmom hab hN P.source hη hη1 B.ca_pos.le
      hγ hγs hD (show 1≤32*(16+C) by linarith only [hC]) (show 1≤16+C by linarith only [hC])
      ha haf hx2 hsp0 hℓ hlog' hCP hmP hJp hr0 hr hcj hJcut hRcut hCR hStartup hStencil
      hp.kt_one hp.r0_nonneg hp.clip_pos score hch2 (by linarith only [hp.radiusAnchor]) hp.physicalTilt
      hp.generalClip hp.unitClip hp.tube hp.radialSquare hp.forwardTime hp.spatial hp.quad hp.radiusTail
      hp.radiusCut hp.short ?_ k z hz
    intro k hk
    exact hRa k.2.val hk.1
  have hCorrect := B.numerical hd1 (zero_le_one.trans hds) hdsd hη hη1 hδ hδ1 hξ hξ4
    hch hp.step_one P.inverseStep xn (min_le_right _ _)
  have hNumReal : paperCorrectorNumerical xn x ≤ ξ^2 := by
    have h := (le_add_of_nonneg_left (bot_le : 0 ≤ paperNumericalCount N J (Nat.ceil (CPic*x)) q
      (fullHorizonPaidCount m Jp) D Csp x c)).trans hCorrect
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ξ)).mp h
  have hist := B.history hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 hch hp.step_one P.selectorUnit
    P.inverseStep hSpan (sq_nonneg εsc) prior oracle hMSEN xn (min_le_right _ _)
  have hHistBB : actualHistoryCharge N J (Nat.ceil (CPic*x)) q (fullHorizonPaidCount m Jp)
      prior oracle a b D C L η cs ch Csp c (ENNReal.ofReal (εsc^2)) ≤ ENNReal.ofReal BB :=
    (le_add_of_nonneg_right bot_le).trans hist
  have hProbe0 := paper_probe_at_actual_capacity hU hD hη hη1 hcs hch hC hL hc hrate hCount
    P.selectorUnit P.selectorPrec P.selectorBank hFloor hBankLarge
  have hq : 0<q := Nat.ceil_pos.mpr (mul_pos (zero_lt_one.trans_le hQ) (zero_lt_one.trans_le hx1))
  have hΘ : 16*Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support+x ≤ κ*D := by
    change 16*Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support+C*L ≤ (16+C)*(ds+L)
    nlinarith only [hintr,mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hds),hL]
  have hLD : L ≤ D := by change L ≤ ds+L; linarith only [hds]
  have hfEq : paperFineStep U D σ = hf := by
    change U/(N:ℝ) = (b-a)/(N:ℝ)
    rw [← hSpan]
  have hLocal : ∀ s : Site N,s.val<N →
      ((Channel.outputLaw prior (uniformClock a b s)).prod μ) (badB s) ≤
        gaussianSiteSourceBudget J q prior oracle a b (cs*η) σ D κ x x (2*c*x) c s := by
    intro s hs
    have H := hProbe0 s.val hs
    have heq : paperFineStep U (ds+Real.log ((d:ℝ)/(η*Real.sqrt δ*ξ)))
        (P.source.step/(4*(C*L))) = hf := hfEq
    rw [heq] at H
    exact selectorBankBad_le_of_log_precision prior oracle (Oracle.measurable_normalizedField hscore) hab
      (mul_pos hcs hη) hσ hq hδ le_rfl (by dsimp [κ]; linarith only [hC]) hD hx2 hrate.le
      (zero_lt_one.trans_le hC) (mul_le_mul_of_nonneg_left hLD
        (zero_le_one.trans hC)) hflo (by positivity) hc hΘ s hs
      H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2
  let excB := fun s : Site N =>
    gaussianSiteSourceBudget J q prior oracle a b (cs*η) σ D κ x x (2*c*x) c s
  let excExtra := fun s : Site N => ∑ j : Level J, if Allowed N J s.val j.val then
    actualRetNum (Nat.ceil (CPic*x)) D Csp x +
      (actualPredNum (fullHorizonPaidCount m Jp) x + ENNReal.ofReal (step hf j.val) *
        (actualTapeCoeff (fullHorizonPaidCount m Jp) x η ch * ENNReal.ofReal (εsc^2))) else 0
  have hExc₀ := analyticPanel_selector_exception_real_le_history prior hd0.le hmom hη.le hab.le hN ν Dr pad hDr
    badB (fun s => measurableSet_selectorBankBad prior a b (cs*η) σ oracle
      (Oracle.measurable_normalizedField hscore) s) excB excExtra hLocal hHistBB hBB
  have hExc : (phys.prod tape).real (anyRawSelectorFail Dr pad N (fun s =>
      (Prod.map id Prod.fst) ⁻¹' selectorBankBad (N := N) (J := J) (q := q) prior a b η σ oracle s)) ≤ BB := by
    simpa only [badB,cs,one_mul] using hExc₀
  have hWidth : a+U=b := by linarith only [hSpan]
  have hC5 : 5 ≤ C := by linarith only [h512]
  have hCap₀ := paper_actual_cap_charge_analytic_clock prior (σa := η) hd0.le hmom hL hC5 ⟨hη,hη1⟩ hch
    (zero_le_one.trans hds) hδ hintr (by linarith only [hU1]) hWidth rfl P.capStep
    (P.capDimension hL (zero_le_one.trans hD) hD2) P.capA P.capAReserve P.capReserve
    oracle (Oracle.measurable_normalizedField hscore) q tape hUL (hdsd.trans hdE)
    hTime.2.2.2.2.1 (by rw [← hSpan]; exact hTime.2.2.2.2.2) P.capLog predict hPredict pad
  have hfDiv : U/(N:ℝ) = hf := hfEq
  let oldM := prescribedCap P.capCoeff U (step (U/(N:ℝ)) J) J x ds
  have hM : oldM = M := congrArg (fun H => prescribedCap P.capCoeff U (step H J) J x ds) hfDiv
  change 4*(phys.prod tape).real {v | siteRun
    (seededRound (select (J:=J) (q:=q) (uniformClock a b) (U/(N:ℝ)) η σ oracle) predict)
    pad v (min oldM N) ≠ terminal N} ≤
    4*(phys.prod tape).real (anyRawSelectorFail
      (seededRound (select (J:=J) (q:=q) (uniformClock a b) (U/(N:ℝ)) η σ oracle) predict)
      pad N (fun s => (Prod.map id Prod.fst) ⁻¹'
        selectorBankBad (N := N) (J := J) (q := q) prior a b η σ oracle s))+8*ξ^2 at hCap₀
  rw [hM, hfDiv] at hCap₀
  have hCap : 4*(phys.prod tape).real {v | siteRun Dr pad v xn ≠ terminal N}≤4*BB+8*ξ^2 :=
    hCap₀.trans (add_le_add_left (mul_le_mul_of_nonneg_left hExc (by norm_num)) _)
  have hε : 0 < ε := Real.exp_pos _
  have hε4 : ε < 1/4 := by
    have he1 : 2 < Real.exp 1 := by
      simpa only [show (1:ℝ)+1=2 by norm_num] using Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
    have he2 : 4 < Real.exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith only [he1,mul_pos (sub_pos.mpr he1) (Real.exp_pos 1)]
    refine (Real.exp_le_exp.mpr (show -x ≤ -2 by linarith only [hx2])).trans_lt ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he2
  have hξ1 : ξ<1 := by linarith only [hξ4]
  have hFinal := paperExecuted_hellinger_at_prescribed_cap F prior hd1 hξ hξ1 hδ hδ1 hmom hN M
    hη hη1 (by linarith only [hx2] : 2≤2+x) h512 hε hε4 hBB μ ν pick predict hPick hPredict pad score hscore hraw
    (paperPaidRowPlan_cache_measurable hab hN η ca m Jp r hmP hr rad score hscore)
    (paperPaidRowPlan_node_measurable hab hN η ca m Jp r hmP hr rad score hscore)
    Good hG hReady (hCook.2 hd0.le hη.le hab.le) hL (show X.b-X.a ≤ X.L from hSpan.trans_le hUL)
    hNumReal le_rfl le_rfl hCap
  dsimp only [PaperPhysicalInput.algorithmOutput] at ⊢
  calc
    _ ≤ 38*ξ^2+(16*CB+4*CB+128)*L^6/η*(εsc^2) := hFinal
    _ = _ := by ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
