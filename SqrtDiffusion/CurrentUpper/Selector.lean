import SqrtDiffusion.Algorithm.DigestionNativeBankSiteSource
import SqrtDiffusion.Algorithm.DigestionNativeNumericalProfiles
import SqrtDiffusion.Algorithm.DigestionNativeTablePredata

/-! Current single-site covariance selector `lem:sel`.
The source event is the actual fixed-precision Gaussian bank event. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Digestion
open SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

/-- Absorb the actual rounded bank size into the exponential probability. -/
theorem actual_selector_numerical_tail {q : ℕ} {ell Q : ℝ}
    (hell : 0 ≤ ell) (hQ : 0 ≤ Q) (hqlo : ell ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ Q*ell) :
    actualSelectorNum q ell 1 ≤ ENNReal.ofReal ((6+2048*Q)*Real.exp (-ell/1024)) := by
  have hp := native_source_numerical_profile 1 0 0 q 0
    (D':=0) (ell:=ell) (Csp:=1) (c:=1) (by norm_num) hell (by norm_num) (by norm_num) hqlo
  have hnum : actualSelectorNum q ell 1 ≤ ENNReal.ofReal ((6+2*q)*Real.exp (-ell/512)) := by
    have hp' : ENNReal.ofReal (Real.exp (-ell))+actualSelectorNum q ell 1 ≤
        ENNReal.ofReal ((6+2*q)*Real.exp (-ell/512)) := by
      simpa [nativeSourceNum, neg_div] using hp
    exact (le_add_left le_rfl).trans hp'
  refine hnum.trans (ENNReal.ofReal_le_ofReal ?_)
  let x := Real.exp (-ell/1024)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hm : ell*x ≤ 1024 := by
    have h := (Real.mul_exp_neg_le_exp_neg_one (ell/1024)).trans
      (Real.exp_le_one_iff.2 (by norm_num : -(1 : ℝ) ≤ 0))
    rw [show -(ell/1024) = -ell/1024 by ring] at h
    dsimp [x]
    nlinarith only [h]
  have hqx : (q : ℝ)*x ≤ 1024*Q := by
    have h₁ := mul_le_mul_of_nonneg_right hqhi hx0
    have h₂ := mul_le_mul_of_nonneg_left hm hQ
    nlinarith only [h₁,h₂]
  have hqxx := mul_le_mul_of_nonneg_right hqx hx0
  have hxSq : x^2 ≤ x := by nlinarith only [mul_nonneg hx0 (sub_nonneg.2 hx1)]
  rw [show -ell/512 = -ell/1024 + -ell/1024 by ring, Real.exp_add]
  change (6+2*(q : ℝ))*(x*x) ≤ (6+2048*Q)*x
  nlinarith only [hqxx,hxSq]

set_option maxHeartbeats 1200000 in
/-- A single actual selector bank satisfies the source covariance sandwich
outside the claimed exponential plus score-error probability. All size and
smallness inputs are the existing jointly calibrated native margins. -/
theorem selector_single_site (p : Parameters) {d : ℕ}
    (g : p.GridSetup d) {Csp cPic : ℝ} (sizes : p.UniformLedgerSizes d Csp cPic)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score))
    (hη : 0 < p.eta) (hδ : 0 < p.delta) {esc : ℝ} (hRisk : HeatScoreRisk prior p.delta score esc)
    (hIntr : SqrtDiffusion.Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support ≤ p.ds)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1)
    (hEll : 2 ≤ p.ell d) (hlogσ : -Real.log p.cSigma ≤ p.ell d)
    (hBankTail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24)
    (hSmallA : 4*p.cSigma ≤ min (1/(32*nativeBankRadiusCoefficient 17)) ((1/32 : ℝ)/8))
    (hSmallB : 4*p.cSigma ≤ (1/8 : ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient 17))
    (hCs : 0 ≤ p.Csel+1)
    (site : Site (p.gridCount d)) (hLive : site.val < p.gridCount d) :
    let cfg := p.config d
    let ell := p.ell d
    let H := availableWeight (p.scaleCount d) (cfg.hf (p.gridCount d)) site
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let bad := fixedBankBad (J:=p.scaleCount d) (q:=p.selectorCount d)
      prior cfg.a cfg.b cfg.precision cfg.sigma oracle site
    ((SqrtDiffusion.Channel.outputLaw prior (uniformClock cfg.a cfg.b site)).prod
      (probeLaw (ι:=Fin d) (p.selectorCount d))) bad ≤
        ENNReal.ofReal ((6+2048*(p.Csel+1))*Real.exp (-ell/1024)+
          nativeBankFactor 17 p.cSigma*H*esc^2*ell^4/p.eta) := by
  intro cfg ell H oracle bad
  have hsource := p.native_bank_site_source g sizes prior score hs hη hδ hRisk hIntr
    hσ hσ1 hEll hlogσ hBankTail hSmallA hSmallB site hLive
  have hb := hsource.1.trans hsource.2
  have he0 : 0 ≤ ell := by linarith only [hEll]
  have hnum := actual_selector_numerical_tail he0 hCs sizes.bankCountLower sizes.bankCountUpper
  have hH : 0 < H := by
    simpa only [H, availableWeight, dite_eq_left hLive] using step_pos g.fine_pos (capacity (p.scaleCount d) site.val hLive)
  have hF : 0 ≤ nativeBankFactor 17 p.cSigma := by unfold nativeBankFactor; positivity
  have hpow : ell^3 ≤ ell^4 := pow_le_pow_right₀ (by linarith only [hEll]) (by decide)
  have hscore : ENNReal.ofReal H*(ENNReal.ofReal (nativeBankFactor 17 p.cSigma*ell^3/p.eta)*ENNReal.ofReal (esc^2)) ≤
      ENNReal.ofReal (nativeBankFactor 17 p.cSigma*H*esc^2*ell^4/p.eta) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hH.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left hpow (div_nonneg
      (mul_nonneg (mul_nonneg hF hH.le) (sq_nonneg esc)) hη.le)
    convert hh using 1 <;> ring
  refine hb.trans ((add_le_add hnum hscore).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The precise deterministic sandwich of `lem:sel`, with the source
covariance level L_H=4 sigma/H and no estimate on an undrawn fine bank. -/
theorem selector_single_site_sandwich (p : Parameters) {d : ℕ} (g : p.GridSetup d)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (oracle : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (site : Site (p.gridCount d)) (hLive : site.val < p.gridCount d)
    (hMax : (p.config d).hf (p.gridCount d) <
      availableWeight (p.scaleCount d) ((p.config d).hf (p.gridCount d)) site)
    (z : EuclideanSpace ℝ (Fin d)) (noise : Fin (p.selectorCount d) → EuclideanSpace ℝ (Fin d))
    (hgood : (z,noise) ∉ fixedBankBad (J:=p.scaleCount d) prior
      (p.config d).a (p.config d).b (p.config d).precision (p.config d).sigma oracle site) :
    let cfg := p.config d
    let H := availableWeight (p.scaleCount d) (cfg.hf (p.gridCount d)) site
    let F := Real.sqrt (SqrtDiffusion.Channel.covarianceEnergy prior (uniformClock cfg.a cfg.b site) z)
    let f := estimate oracle (uniformClock cfg.a cfg.b site) cfg.precision z noise
    (3/4 : ℝ)*F-(4*cfg.sigma/H)/32 ≤ f ∧ f ≤ (5/4 : ℝ)*F+(4*cfg.sigma/H)/32 := by
  intro cfg H F f
  have hc : capacity (p.scaleCount d) site.val hLive ≠ 0 := by
    intro h0
    simp [availableWeight,hLive,h0,step,cells] at hMax
  have h := notMem_fixedBankBad_sandwich prior cfg.a cfg.b cfg.precision cfg.sigma oracle
    site hLive hc g.fine_pos z noise hgood
  have hH : H =
      step ((cfg.b-cfg.a)/(p.gridCount d : ℝ)) (capacity (p.scaleCount d) site.val hLive) := by
    simp [H,availableWeight,hLive,ProgramConfig.hf]
  dsimp only at h
  rw [← hH] at h
  have hm : cfg.sigma/(8*H) = (4*cfg.sigma/H)/32 := by ring
  simpa only [hm] using h

/-- Absolute selector constants are fixed before any problem data. All
required calibration properties are proved by the existing native tuning. -/
structure SelectorCalibration where
  pre : NativeTablePredata
  Cstar : ℝ
  confidence : pre.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing Cstar

theorem exists_selector_calibration : Nonempty SelectorCalibration := by
  obtain ⟨pre⟩ := exists_native_table_predata
  obtain ⟨C,_,_,hC⟩ := pre.tuning.nativeTable.choose_absolute_confidence 17 1 paperFixedSpacing 0 0
  exact ⟨⟨pre,C,hC⟩⟩

set_option maxHeartbeats 1400000 in
/-- Source single-site probability with every calibration and size gate
discharged at one fixed set of absolute constants. No prior second moment
is needed for this standalone selector estimate. -/
theorem selector_single_site_calibrated (cal : SelectorCalibration) {d : ℕ}
    (hd : 1 ≤ d) {ds ε δ η esc : ℝ} (hds : 1 ≤ ds) (hdsd : ds ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : intrinsic prior δ ≤ ds)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) (hRisk : HeatScoreRisk prior δ score esc) :
    let p := cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    ∀ site : Site (p.gridCount d), site.val < p.gridCount d →
    let cfg := p.config d
    let ell := p.ell d
    let H := availableWeight (p.scaleCount d) (cfg.hf (p.gridCount d)) site
    let bad := fixedBankBad (J:=p.scaleCount d) (q:=p.selectorCount d) prior
      cfg.a cfg.b cfg.precision cfg.sigma (Function.uncurry (Oracle.normalizedField score)) site
    ((SqrtDiffusion.Channel.outputLaw prior (uniformClock cfg.a cfg.b site)).prod
      (probeLaw (ι:=Fin d) (p.selectorCount d))) bad ≤
      ENNReal.ofReal ((6+2048*(p.Csel+1))*Real.exp (-ell/1024)+
        nativeBankFactor 17 p.cSigma*H*esc^2*ell^4/p.eta) := by
  intro p site hLive
  let T := cal.pre.tuning
  let Csp := paperFixedSpacing
  let cPic := paperFixedPicard
  have hsp : 2 ≤ Csp := by norm_num [Csp,paperFixedSpacing]
  have hsp0 : 0 < Csp := by linarith
  have hpic : 0 ≤ cPic := by norm_num [cPic,paperFixedPicard]
  have hσ : 0 < p.cSigma := T.sigmaScale_pos
  have hσhalf : p.cSigma ≤ 1/2 := T.sigmaScale_le_half
  have hσ1 : p.cSigma ≤ 1 := by linarith
  have hC : 2 ≤ p.Cstar := by
    change 2 ≤ cal.Cstar
    linarith only [cal.confidence.large]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 hσ hσhalf hC
  have sizes := p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1 hσ hσhalf
    T.hCJ.le T.hCr.le T.hCm.le (by change 1 ≤ (1 : ℝ); exact le_rfl) hsp hpic cal.confidence.retained
  obtain ⟨hL,_,_,_,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have he : p.ell d = cal.Cstar*p.baseLog d := rfl
  have hDlog : Real.log (p.config d).D ≤ cal.Cstar*p.baseLog d := by
    simpa only [he] using sizes.bankLog
  obtain ⟨hInner,hLog,hTail,_⟩ := cal.confidence.actual_margins hL g.dimension hDlog
    (by norm_num : 1 ≤ (1 : ℝ)) hsp0
  have hE2 : 2 ≤ p.ell d := by
    have hh := (le_div_iff₀ hsp0).1 hInner
    rw [← he] at hh
    linarith only [hh,hsp]
  have hlogs : -Real.log p.cSigma ≤ p.ell d := by
    change -Real.log cal.pre.tuning.nativeTable.cSigma ≤ p.ell d
    rw [he]
    exact hLog
  have htail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24 := by
    simpa only [he] using hTail
  exact selector_single_site p g sizes prior score hs hη hδ hRisk hIntr hσ hσ1 hE2 hlogs htail
    cal.pre.bankSmallA cal.pre.bankSmallB (by change 0 ≤ (1 : ℝ)+1; norm_num) site hLive

end SqrtDiffusion.CurrentUpper
