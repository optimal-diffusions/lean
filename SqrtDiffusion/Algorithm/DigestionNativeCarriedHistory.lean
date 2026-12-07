import SqrtDiffusion.Algorithm.DigestionNativeCarriedMeasure
import SqrtDiffusion.Algorithm.DigestionNativeAllAddressPredictor
import SqrtDiffusion.Algorithm.DigestionFixedBadCount
import SqrtDiffusion.Algorithm.DigestionUniformBankCalibration
import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetLedger

/-! Native shared-history accuracy source. The very same measured
admissible good event appears in the right terminal proof, and the exact
dynamic/nominal loss is then summed over allowed physical dyadic lengths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Posterior
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local instance nativeCarriedHistoryAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by unfold Allowed; infer_instance

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 3000000 in
theorem Parameters.nativeCarried_history_bad (p : Parameters) (d : ℕ) (g : p.GridSetup d)
    (prior : Measure V[d]) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hScore : Measurable (Function.uncurry score))
    {Dprior conf L₀ bLog Csp cPic kt r₀ rL : ℝ}
    (hC : 0 ≤ Dprior)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hca : 0 < p.Ca⁻¹)
    (hδ : 0 < p.delta) (hds : 0 ≤ p.ds)
    (hIntrinsic : Channel.intrinsicDimension d p.delta prior.support ≤ p.ds)
    (P : SelectedMargins.PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) bLog Csp)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀) (hL₁ : 2 ≤ conf*L₀)
    (hEll : Csp*(conf*L₀) = p.ell d) (hK : 2 ≤ p.ell d)
    (hlog : Real.log (2+4*(p.config d).D) ≤ bLog*(Csp*(conf*L₀)))
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*(32*(16+1))+22) ≤ Csp)
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) (1/512) ≤ cPic)
    (hStep : (conf*L₀)*(4*(p.config d).sigma) = P.step)
    (Λ : PaperCommonLocalMargins p.Ca⁻¹ (1/512) 1 P.step kt r₀ rL p.Cclip)
    (hm : 0 < (p.config d).m) (hJ : 0 < (p.config d).Jp) (hr0 : 0 < (p.config d).r)
    (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (hStencil : 8*((p.config d).r:ℝ)^2 ≤ (1/16)*((p.config d).m:ℝ))
    (hjCut : (1/2:ℝ)^(p.config d).Jp ≤ (1/16)*p.eta*Real.sqrt p.eta)
    (hrCut : (1/2:ℝ)^(p.config d).r ≤ 1*Real.sqrt p.eta)
    (hmargin : p.Ca⁻¹*p.eta*((p.config d).m:ℝ) ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1)
    (hlogD : Real.log (p.config d).D ≤ p.ell d) (hlogσ : -Real.log p.cSigma ≤ p.ell d)
    (hBankTail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24)
    (hSmallA : 4*p.cSigma ≤ min (1/(32*nativeBankRadiusCoefficient (16+1))) ((1/32:ℝ)/8))
    (hSmallB : 4*p.cSigma ≤ (1/8:ℝ)^2/
      (72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient (16+1)))
    (hq : 0 < p.selectorCount d)
    (pad : Draw (p.scaleCount d) (RetainedVisitData d))
    (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc (p.config d).a (p.config d).b,
      (∫⁻ z,learnedErrorSq prior (Function.uncurry (Oracle.normalizedField score))
        u z ∂Channel.outputLaw prior u) ≤ err) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let q := p.selectorCount d
    let L₁ := conf*L₀
    let ell := Csp*L₁
    let KPic := Nat.ceil (cPic*L₁)
    let Good := c.nativeCarriedGood (N := N) (J := J) hm hr prior score
      (4*c.D) (16+1) (32*(16+1)) (1/16) (P.amp*ell) ell KPic
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι:=Fin d) q) B (c.nativeSelector_measurable g.time g.count score hScore)
    let Pred := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hScore)
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hC hMom hη.le g.time.le N
    let exactRows := pairRows (J:=J) (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hC hMom hη.le N)
    let exactHistory := exactLaw S Pred pad exactRows (initialMarginal base) m
    let np := fullHorizonPaidCount c.m c.Jp
    let bankCost := fun s : Site N => gaussianSiteSourceBudget J q prior
      (Function.uncurry (Oracle.normalizedField score)) c.a c.b
      (siteCoefficient (J:=J) (c.hf N) c.precision s) c.sigma (4*c.D) (16+1)
      ell ell (2*1*ell) 1 s
    let reNum := ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (4*c.D)*ENNReal.ofReal (Real.exp (-ell/2))
    let predNum := actualPredNum np L₁
    let predCoeff := actualTapeCoeff np L₁ c.eta P.step
    (∫⁻ w,∑ i : Fin m,badVisitFlag i (rowGood (closeGoodAdmissible Good) i)
      (recordedAugmentation i m i.isLt w) ∂exactHistory) ≤
      ∑ s : Site N, if s.val < N then
        (ENNReal.ofReal (Real.exp (-ell))+bankCost s)+
        ∑ j : Level J, if Allowed N J s.val j.val then
          reNum+(predNum+ENNReal.ofReal (c.stepAt N j)*(predCoeff*err)) else 0 else 0 := by
  intro c N J q L₁ ell KPic Good B R S Pred m base exactRows exactHistory np bankCost reNum predNum predCoeff
  have hL₁₀ : 0 ≤ L₁ := by linarith only [hL₁]
  have hD : 1 ≤ 4*c.D := by have H : 1 ≤ c.D := g.dimension; linarith only [H]
  have hκ : (1:ℝ) ≤ 16+1 := by norm_num
  have hPrec : 0 < c.precision := div_pos g.step
    (mul_pos (zero_lt_one.trans_le g.confidence) (zero_lt_one.trans_le g.dimension))
  have hTheta : 16*Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support+ell ≤
      (16+1)*(4*c.D) := by
    rw [Fintype.card_fin]
    have hE : 0 ≤ ell := by rw [show ell = p.ell d from hEll]; exact zero_le_one.trans g.confidence
    have hcD : c.D = p.ds+ell := by change p.ds+p.ell d = _; rw [show ell = p.ell d from hEll]
    nlinarith only [hIntrinsic,hds,hE,hcD]
  have hLevels (s : Site N) (j : Level J) (_ : Allowed N J s.val j.val) :
      let h := step ((c.b-c.a)/(N:ℝ)) j.val
      let lev := 4*c.sigma/h
      1 ≤ lev ∧ lev ≤ 2*(4*c.D) ∧ L₁*h*Real.sqrt (4*c.D) ≤ P.step := by
    obtain ⟨_,hL,hLD,_,hs,_⟩ := p.proof_grid_overlay d g hL₁₀ j
    exact ⟨hL,hLD,hs.trans hStep.le⟩
  have hF0 := p.proof_grid_finest_covariance d g (show 0 ≤ (16+1:ℝ) by norm_num)
    (show 32*(16+1) ≤ 32*(16+1:ℝ) from le_rfl)
  let cut := fun (_ : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/c.stepAt N j))
  let PG := c.predictorCoherentGood hm hr prior score (fun s j => cut s j/1024)
    (fun s j => cut s j/256) (fun s j => ENNReal.ofReal ((cut s j/256)^2))
  let hPG := c.predictorCoherentGood_measurable hm hr prior score hScore
    (fun s j => cut s j/1024) (fun s j => cut s j/256) (fun s j => ENNReal.ofReal ((cut s j/256)^2))
  let bp := fun (_ : Site N) (j : Level J) =>
    predNum+ENNReal.ofReal (c.stepAt N j)*(predCoeff*err)
  have hG := (p.nativeCarriedGood_all_measurable d g prior score hScore hMom P hconf hL₀
    hlog hsp hStep hm hr (cPic := cPic)).1
  have hClose :
      (∫⁻ w,∑ i : Fin m,badVisitFlag i (rowGood (closeGoodAdmissible Good) i)
        (recordedAugmentation i m i.isLt w) ∂exactHistory) =
      (∫⁻ w,∑ i : Fin m,badVisitFlag i (rowGood Good i)
        (recordedAugmentation i m i.isLt w) ∂exactHistory) :=
    c.nativeHistory_badCount_close_admissible g.time g.count score hScore J q pad prior hC hη.le hMom Good hG
  rw [hClose]
  have hPred := p.nativeCarriedPredictor_budget d g prior score hScore hC hMom hη hη1 hca P
    hconf hL₀ hL₁ hlog hsp hCP hStep Λ hm hJ hr0 hr hStencil hjCut hrCut hmargin err hMSE
  let bank := fun s hs => p.uniform_native_bank_margins g hσ hσ1 (κ:=16+1) (c:=1)
    (by norm_num) hlogD hlogσ hBankTail hSmallA hSmallB s hs
  have hE : ell ≤ 1*(4*c.D) := by
    have hpos : 0 ≤ ell := by rw [show ell = p.ell d from hEll]; exact zero_le_one.trans g.confidence
    have hcD : c.D = p.ds+ell := by change p.ds+p.ell d = _; rw [show ell = p.ell d from hEll]
    linarith only [hpos,hcD,hds]
  have hKE : 2 ≤ ell := by rw [show ell = p.ell d from hEll]; exact hK
  have hL : 0 < 2*1*ell := by linarith only [hKE]
  have hLedger := analyticPanel_fixed_exactLaw_badCount_le_source_picard_predictor
    (N:=N) (J:=J) (q:=q) hq prior
    (δ:=p.delta) (tail:=ell) (k:=ell) (rate:=2) (bOrd:=1) (floor:=4) (c:=1)
    hC hMom hη.le g.time g.count hδ (show c.b ≤ -Real.log p.delta/2 from le_rfl)
    hPrec g.step hκ hD hKE
    (by norm_num) (by norm_num) hE (by norm_num) hL (by norm_num) hTheta KPic P
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    hconf hL₀ hlog (show 0 ≤ (32*(16+1):ℝ) by norm_num)
    (show (32*(16+1):ℝ) ≤ (32*(16+1))*conf by nlinarith only [hconf])
    hsp hF0 hStep hLevels (by
      intro s hs
      have H := (bank s hs).2.2.2
      simpa only [nativeBankMomentConstant,nativeBankRadiusCoefficient,ell,L₁,hEll,
        ProgramConfig.hf,N,c,J,mul_assoc,mul_one] using H)
    (Function.uncurry (Oracle.normalizedField score)) (Oracle.measurable_normalizedField hScore)
    (nativeNodalLaw d) R (c.nativeRecorder_measurable score hScore) pad m PG hPG bp hPred
  exact hLedger

end SqrtDiffusion.Algorithm.Digestion
