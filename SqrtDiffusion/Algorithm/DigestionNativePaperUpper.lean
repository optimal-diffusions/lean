import SqrtDiffusion.Algorithm.DigestionNativeTablePredata
import SqrtDiffusion.Algorithm.DigestionNativeCarriedHistory
import SqrtDiffusion.Algorithm.DigestionNativeCarriedRawPenalties
import SqrtDiffusion.Algorithm.DigestionNativeTimeoutCalibrated
import SqrtDiffusion.Algorithm.DigestionNativeE3Closeout
import SqrtDiffusion.Algorithm.DigestionNativeInitial
import SqrtDiffusion.Algorithm.DigestionNativeRelease

/-! Theorem 1.1 for the actual revised right-cell Algorithm 6.2. Both the
physical cutoff legality and the deterministic work bound hold for every
raw reply trace of exactly the same program whose law is compared. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Diffusion SqrtDiffusion.Digestion
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- Theorem 1.1 for the literal right-cell executable with a supplied upper
bound on intrinsic dimension. The same oracle trace pays for the stronger
square budget, the manuscript's unhalved Hellinger bound and its TV corollary. -/
theorem paper_revised_counted_sampler_Hellinger :
    ∃ (table : FixedTableConstants) (Cstar : ℝ), 0 < Cstar ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (prior : Measure (V[d])) [IsProbabilityMeasure prior],
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
      ∀ (ε δ η εsc : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 → 0 ≤ εsc →
      ∀ (ds : ℝ), intrinsic prior δ ≤ ds → ds ≤ (d:ℝ) →
      ∀ (score : ℝ → V[d] → V[d]) (_hs : Measurable (Function.uncurry score)),
      HeatScoreRisk prior δ score εsc →
      let p := table.install Cstar ds ε δ η
      let c := p.config d
      ∃ (hab : c.a < c.b) (hN : 0 < p.gridCount d) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m),
        let S := c.nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
          hab hN hm hr
        let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score _hs
        (∀ w y tr, Replies (S.program w) y tr →
          (tr.length:ℝ) ≤ (Real.sqrt p.ds+η*p.ds)*(p.ell d)^6 ∧
          ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        squaredHellinger (gaussianVarianceTarget prior δ) (S.outputLaw score) ≤
          ε^2+(εsc/Real.sqrt η*(p.ell d)^3)^2 ∧
        Real.sqrt (squaredHellinger (gaussianVarianceTarget prior δ) (S.outputLaw score)) ≤
          ε+εsc/Real.sqrt η*(p.ell d)^3 ∧
        totalVariationDistance (S.outputLaw score) (gaussianVarianceTarget prior δ) ≤
          ε+εsc/Real.sqrt η*(p.ell d)^3 := by
  obtain ⟨pre⟩ := exists_native_table_predata
  let T := pre.tuning
  let table := T.nativeTable
  let Csp := paperFixedSpacing
  let cPic := paperFixedPicard
  let rate : ℝ := 1/(512*Csp)
  let Size : ℝ := paperPredictorCubic table.CJ table.Cr table.Cm
  have hsp : 2 ≤ Csp := by norm_num [Csp,paperFixedSpacing]
  have hsp1 : 1 ≤ Csp := by linarith only [hsp]
  have hsp0 : 0 < Csp := zero_lt_one.trans_le hsp1
  have hpic : 0 ≤ cPic := by norm_num [cPic,paperFixedPicard]
  have hσ : 0 < table.cSigma := T.sigmaScale_pos
  have hσ1 : table.cSigma ≤ 1/2 := T.sigmaScale_le_half
  have hCJ : 0 ≤ table.CJ := T.hCJ.le
  have hCr : 0 ≤ table.Cr := T.hCr.le
  have hCm : 0 ≤ table.Cm := T.hCm.le
  have hCs : 1 ≤ table.Csel := le_rfl
  have hCK : 0 ≤ table.CK := by change 0 ≤ nativeCapCoefficient; norm_num [nativeCapGuard]
  have hCO : 0 ≤ table.CO := by change 0 ≤ nativeOccupationCoefficient; norm_num
  have hSize : 0 ≤ Size := by unfold Size paperPredictorCubic; positivity
  have hClip : 0 < table.Cclip := T.localMargins.clip_pos
  have hRate : 0 < rate := by unfold rate; positivity
  obtain ⟨Cn,_,hNumConf⟩ := native_source_cap_choose_confidence
    (F:=1+1/table.cSigma) (Q:=table.Csel+1) (P:=Size) (U:=cPic/Csp+2) (Cp:=1) (Csp:=Csp)
    (by positivity) (by linarith only [hCs]) hSize (by positivity) le_rfl hsp1
  obtain ⟨Cc,_,hClipConf⟩ := native_clipping_visit_choose_confidence
    (A:=table.clipCoefficient) (rate:=rate) (by unfold FixedTableConstants.clipCoefficient; positivity) hRate
  obtain ⟨Cstar,hCn,hCc,hConf⟩ := table.choose_absolute_confidence 17 1 Csp Cn Cc
  have hCstar : 0 < Cstar := by linarith only [hConf.large]
  refine ⟨table,Cstar,hCstar,?_⟩
  intro d hd prior hProb hMom ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc ds hdsLow hdsHigh score hs hRisk p c
  let N := p.gridCount d
  let J := p.scaleCount d
  let q := p.selectorCount d
  let ell := p.ell d
  let L := p.baseLog d
  let x := 2*L
  let conf := Cstar/(2*Csp)
  let L₁ := conf*x
  let P := T.analytic
  let K := ⌈cPic*(ell/Csp)⌉₊
  let np := fullHorizonPaidCount c.m c.Jp
  let Dmom : ℝ := d
  have hDmom : 0 ≤ Dmom := Nat.cast_nonneg d
  have hds : 1 ≤ p.ds := (one_le_intrinsic prior δ).trans hdsLow
  have hdsd : p.ds ≤ d := hdsHigh
  have hintr : Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support ≤ p.ds := hdsLow
  have hintr' : Channel.intrinsicDimension d p.delta prior.support ≤ p.ds := by simpa only [Fintype.card_fin] using hintr
  have hσp : 0 < p.cSigma := hσ
  have hσp1 : p.cSigma ≤ 1/2 := hσ1
  have hConf2 : 2 ≤ Cstar := by linarith only [hConf.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1.le hσp hσp1 hConf2
  have sizes := p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1.le hσp hσp1 hCJ hCr hCm
    hCs hsp hpic hConf.retained
  obtain ⟨hL,hAccuracy,_,_,hTL,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1.le
  have hConf1 : 1 ≤ Cstar := by linarith only [hConf.large]
  have he : ell = Cstar*L := rfl
  have hL₁Eq : L₁ = ell/Csp := by unfold L₁ conf x; rw [he]; ring
  have hEllEq : Csp*L₁ = ell := by rw [hL₁Eq]; field_simp
  have hX : 1 ≤ x := by unfold x; linarith only [hL]
  have hconf : 1 ≤ conf := by
    unfold conf
    apply (le_div_iff₀ (by positivity : 0 < 2*Csp)).2
    have h := hConf.inner
    linarith only [h,hsp0]
  obtain ⟨hInner,hLogσ,hBankT,hPersLog⟩ := hConf.actual_margins hL g.dimension
    (he ▸ sizes.bankLog) (by norm_num : 1 ≤ (1:ℝ)) hsp0
  have hL₁ : 2 ≤ L₁ := by rwa [hL₁Eq,he]
  have hE2 : 2 ≤ ell := by
    rw [← hEllEq]
    have h := mul_le_mul_of_nonneg_right hsp1 (show 0 ≤ L₁ by linarith only [hL₁])
    linarith only [h,hL₁]
  have he0 : 0 ≤ ell := zero_le_one.trans g.confidence
  have hLog : Real.log (2+4*c.D) ≤ (2/Csp)*(Csp*(conf*x)) := by
    change _ ≤ (2/Csp)*(Csp*L₁)
    rw [hEllEq]
    exact sizes.retainedLog.trans_eq (by ring)
  have hspBound : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*(32*(16+1))+22) ≤ Csp := by
    rw [show (32*(16+1):ℝ) = 544 by norm_num]
    exact paper_fixed_predictor_margins.1
  have hPicBound : (2/Csp)*Csp+2*SelectedMargins.picardSlackCoeff (1/32) (1/512) ≤ cPic :=
    paper_fixed_predictor_margins.2.1
  have hSigmaEq : p.cSigma = Csp*P.step/4 := rfl
  have hStep : L₁*(4*c.sigma) = P.step := by
    rw [hL₁Eq]
    change (ell/Csp)*(4*(p.cSigma/ell)) = _
    rw [hSigmaEq]
    field_simp [hsp0.ne', (zero_lt_one.trans_le g.confidence).ne']
  have hPEq : P.step = 4*p.cSigma/Csp := by rw [hSigmaEq]; field_simp
  have hTiny : 16*p.Cclip^2*c.sigma*ell ≤ 1/128 := by
    have hSEq : c.sigma*ell = p.cSigma :=
      div_mul_cancel₀ _ (zero_lt_one.trans_le g.confidence).ne'
    have hv : 16*p.Cclip^2*c.sigma*ell = 4*T.clip^2*Csp*P.step := by
      rw [show 16*p.Cclip^2*c.sigma*ell = 16*p.Cclip^2*(c.sigma*ell) by ring,
        hSEq,hSigmaEq]
      change 16*T.clip^2*(Csp*P.step/4) = _
      ring
    rw [hv]
    exact T.clipSmall
  have hca : 0 < p.Ca⁻¹ := by change 0 < (T.ca⁻¹)⁻¹; simpa only [inv_inv] using T.hca
  have hCa : 0 < c.Ca := inv_pos.mpr T.hca
  have hMesh := T.actual_mesh ds ε δ η Cstar nativeCapCoefficient nativeOccupationCoefficient 1 d hη hη1
  obtain ⟨hr0,hJ,hm,hr,hStencil,hJcut,hRcut,hMargin⟩ := hMesh
  have hpEq : p = T.parameters ds ε δ η Cstar nativeCapCoefficient nativeOccupationCoefficient 1 :=
    T.nativeTable_install Cstar ds ε δ η
  have hMargin' : p.Ca⁻¹*η*((p.config d).m:ℝ) ≤ 1 := by
    rw [hpEq]
    exact hMargin
  have hCaM : c.eta*(c.m:ℝ) ≤ c.Ca := (div_le_one hCa).1 (by
    change η*((p.config d).m:ℝ)/p.Ca ≤ 1
    simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hMargin')
  let Lm : PaperCommonLocalMargins p.Ca⁻¹ (1/512) 1 P.step T.kt T.r₀ T.rL p.Cclip :=
    by simpa only [p,c,table,LocalTuning.nativeTable,FixedTableConstants.install,inv_inv] using T.localMargins
  let pad : Draw J (RetainedVisitData d) := (0,(0,fun _ => 0))
  have hCount := p.rawBudget_le_literal_rate hd hds hdsd hη hη1 hδ hδ1 hε hε1.le hσp hσp1
    hCJ hCr hCm (zero_le_one.trans hCs) hCK hCO hConf.large hConf.count
  have hLocalReady := p.nativeCarriedGood_ready d g prior score hs hDmom hMom hη hη1 hca.le hE2
    P hL₁ hLog hspBound hPicBound hStep T.stepHalf Lm hTiny hm hJ hr0 hr hStencil
    (by norm_num : (0:ℝ) ≤ 1/16) hJcut hRcut (by norm_num) (by norm_num)
  let Good := closeGoodAdmissible (c.nativeCarriedGood (N:=N) (J:=J) hm hr prior score
    (4*c.D) (16+1) (32*(16+1)) (1/16) (P.amp*(Csp*L₁)) (Csp*L₁) (⌈cPic*L₁⌉₊))
  have hGM := (p.nativeCarriedGood_all_measurable d g prior score hs hMom (cPic:=cPic) P
    hconf hX hLog hspBound hStep hm hr).2
  let localNum := 90*Real.exp 1*(4*c.Cclip^2*c.sigma*(16:ℝ)^(-(2+L₁)))+4*(2:ℝ)^(-c.ell)
  let coeff := 4*(1+c.eta)^2/c.eta
  let ScoreS := nativeBankFactor 17 p.cSigma*ell^3/p.eta
  let ScoreP := nativePredictorFactor np p.cSigma*ell/p.eta
  let Gain := globalNativeScore J (c.b-c.a) ScoreS ScoreP
  let Num := nativeSourceNum N J K q np (4*c.D) ell Csp
  let NumTail := ((N*(J+1):ℕ):ℝ)*
    (2*((2+6*(Real.exp 1+1))*Real.exp (-(4*1*ell))))
  let Bad := Num+Gain*εsc^2
  let Cap := ε^4/16+(Num+NumTail)+Gain*εsc^2
  have hS0 : 0 ≤ c.sigma := g.step.le
  have hD0 : 0 ≤ c.D := zero_le_one.trans g.dimension
  have hNum0 : 0 ≤ Num := by unfold Num nativeSourceNum; positivity
  have hG0 : 0 ≤ Gain := by
    unfold Gain globalNativeScore ScoreS ScoreP nativeBankFactor nativePredictorFactor
    have hT := (sub_pos.mpr g.time).le
    positivity
  have hB0 : 0 ≤ Bad := by unfold Bad; positivity
  have hL0 : 0 ≤ localNum := by unfold localNum; positivity
  have hcoef : 0 < coeff := by unfold coeff; positivity
  have hBankA : 4*p.cSigma ≤ nativeBankSmallA := pre.bankSmallA
  have hBankB : 4*p.cSigma ≤ nativeBankSmallB := pre.bankSmallB
  have hMSE (u : ℝ) (hu : u ∈ Icc c.a c.b) :
      (∫⁻ z, learnedErrorSq prior (Function.uncurry (Oracle.normalizedField score))
        u z ∂Channel.outputLaw prior u) ≤ ENNReal.ofReal (εsc^2) :=
    posteriorScoreError_le_of_heatScoreRisk hδ hu.2 hRisk
  have hQ : 0 < q := Nat.cast_pos.mp (zero_lt_one.trans_le (g.confidence.trans sizes.bankCountLower))
  have hHist := p.nativeCarried_history_bad d g prior score hs hDmom hMom hη hη1 hca hδ
    (zero_le_one.trans hds) hintr' P hconf hX hL₁ hEllEq hE2 hLog hspBound hPicBound
    hStep Lm hm hJ hr0 hr hStencil hJcut hRcut hMargin hσp (hσp1.trans (by norm_num))
    sizes.bankLog hLogσ hBankT
    (by simpa only [nativeBankSmallA,show (16+1:ℝ)=17 by norm_num] using hBankA)
    (by simpa only [nativeBankSmallB,show (16+1:ℝ)=17 by norm_num] using hBankB)
    hQ pad (ENNReal.ofReal (εsc^2)) hMSE
  have hRaw := p.native_carried_raw_penalties g sizes prior score hs hη hδ hRisk hintr
    hσp (hσp1.trans (by norm_num)) hsp1 hE2 hLogσ hBankT hBankA hBankB
  have hLE : conf*x = p.ell d/Csp := hL₁Eq
  have hEE : paperFixedSpacing*(conf*x) = p.ell d := hEllEq
  have hED : paperFixedSpacing*(p.ell d/Csp) = p.ell d := by
    change Csp*(ell/Csp) = ell
    exact mul_div_cancel₀ _ hsp0.ne'
  have hBad := hHist.trans (show _ ≤ ENNReal.ofReal Bad from by
    simpa only [hEE,hLE,hED,hPEq,show (16+1:ℝ)=17 by norm_num,mul_one] using hRaw.2.1)
  let bank := fun s : Site N => gaussianSiteSourceBudget J q prior
    (Function.uncurry (Oracle.normalizedField score)) c.a c.b
    (siteCoefficient (J:=J) (c.hf N) c.precision s) c.sigma (4*c.D) 17 ell ell (2*ell) 1 s
  have hCap0 := p.native_timeout_of_fixed_bank hd g hη hη1 hδ hδ1 hε hσp prior hMom hintr
    score hs pad nativeCapGuard (Cp:=1) (exc:=Bad) (by norm_num) (by norm_num [nativeCapGuard]) hB0
    (by change _ ≤ 5*nativeOccupationCoefficient; norm_num) (by change _ ≤ nativeCapCoefficient; rfl)
    (by
      have h := pre.persistenceSmall
      change 16*p.cSigma ≤ (1/16200000:ℝ)^2 at h
      simpa only [one_pow,mul_one] using h)
    hPersLog bank hRaw.1 hRaw.2.2
  have hCap := hCap0.trans_eq (show Bad+NumTail+ε^4/16 = Cap from by
    unfold Bad Cap
    ring)
  have hSigmaU : c.sigma ≤ p.cSigma := div_le_self hσp.le g.confidence
  have hLocalExp : localNum ≤ table.clipCoefficient*Real.exp (-(rate*ell)) := by
    unfold localNum
    rw [hL₁Eq]
    exact c.native_E3_final_envelope g.fine_pos hη hS0 hSigmaU he0 hsp1
  have hLocalErr := hClipConf p hCc hd hds hdsd hη hη1 hδ hδ1 hε hε1.le hCount hLocalExp
  have hNumTail := hNumConf (N:=N) (J:=J) (K:=K) (q:=q) (np:=np)
    hCn hL g.dimension sizes.dimensionGrowth hε hAccuracy g.confidence sizes.fineCount sizes.depth
    sizes.bankCountUpper sizes.nCells sizes.nPicard
  have hEllPrint : Cstar*p.baseLog d = ell := rfl
  have hNumTail' : 20*Num+4*NumTail ≤ ε^2/6 := by
    simpa only [Num,NumTail,← mul_assoc,hEllPrint] using hNumTail
  change 8*(c.cap N J:ℝ)*localNum ≤ ε^2/12 at hLocalErr
  have hNum := native_sum_numerical_reserves hLocalErr hNumTail'
  have hDepth₀ : (J:ℝ)+1 ≤ 3*(Cstar*L) := sizes.depth
  have hDepth : (J:ℝ)+1 ≤ 3*Cstar*L := by simpa only [mul_assoc] using hDepth₀
  have hDrift := native_combined_score_reserve (np:=np) (J:=J) hη hη1 hL hConf1 g.confidence
    (sub_nonneg.mpr g.time.le) hTL hDepth hσp hSize sizes.nCells hConf.score
  have hInit := p.native_initializer_square_bound (show 0 < d by omega)
    g.count hε hη.le g.time.le prior hMom
  refine ⟨g.time,g.count,hm,hr,?_⟩
  let S := c.nativeCountedSamplerRight d N J q g.time g.count hm hr
  let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score hs
  have H := c.right_counted_sampler_hellinger_sq_of_native_ledgers g.time g.count hm hr score hs J q pad prior
    hDmom hη hη1 hε.le hε1.le hδ rfl hMom hRisk Good hGM hL0 hcoef hB0 hLocalReady
    le_rfl le_rfl hNum hDrift hJ hCa.le hCaM g.selector hCount hInit hBad hCap
  have hu : 0 ≤ εsc/Real.sqrt η*(p.ell d)^3 :=
    mul_nonneg (div_nonneg hsc (Real.sqrt_nonneg _)) (pow_nonneg he0 3)
  exact ⟨H.1,H.2,hellinger_le_of_square_budget _ _ hε.le hu H.2,
    tv_le_of_square_budget _ _ hε.le hu H.2⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- Historical December 2 TV endpoint, with its original statement. -/
theorem paper_revised_counted_sampler_TV :
    ∃ (table : FixedTableConstants) (Cstar : ℝ), 0 < Cstar ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (prior : Measure (V[d])) [IsProbabilityMeasure prior],
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
      ∀ (ε δ η εsc : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 → 0 ≤ εsc →
      ∀ (score : ℝ → V[d] → V[d]) (_hs : Measurable (Function.uncurry score)),
      HeatScoreRisk prior δ score εsc →
      let p := table.install Cstar (intrinsic prior δ) ε δ η
      let c := p.config d
      ∃ (hab : c.a < c.b) (hN : 0 < p.gridCount d) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m),
        let S := c.nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
          hab hN hm hr
        let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score _hs
        (∀ w y tr, Replies (S.program w) y tr →
          (tr.length:ℝ) ≤ (Real.sqrt p.ds+η*p.ds)*(p.ell d)^6 ∧
          ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        totalVariationDistance (S.outputLaw score) (gaussianVarianceTarget prior δ) ≤
          ε+εsc/Real.sqrt η*(p.ell d)^3 := by
  obtain ⟨table,Cstar,hC,h⟩ := paper_revised_counted_sampler_Hellinger
  refine ⟨table,Cstar,hC,?_⟩
  intro d hd prior _ hMom ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc score hs hRisk
  obtain ⟨hab,hN,hm,hr,htrace,_,_,hTV⟩ :=
    h d hd prior hMom ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc
      (intrinsic prior δ) le_rfl (intrinsic_le_ambient hd prior δ) score hs hRisk
  exact ⟨hab,hN,hm,hr,htrace,hTV⟩

end SqrtDiffusion.Algorithm.Digestion
