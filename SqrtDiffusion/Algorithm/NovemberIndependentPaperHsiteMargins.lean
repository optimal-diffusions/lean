import SqrtDiffusion.Algorithm.NovemberIndependentPaperHsite

/-! The project’s exact global predictor estimate with literal recorded
tape. The only analytic predictor premise is its already-proved local
first-failure inequality on the same retained starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local instance independentHsiteMarginsAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 2600000 in
theorem paper_raw_hsite_from_physical_score_and_common_margins
    {N J q : ℕ} (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ tail κ D k rate L c bOrd floor σa σh : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a < b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hσa : 0 < σa) (hσh : 0 < σh)
    (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hk : 2 ≤ k) (hrate : 0 ≤ rate)
    (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D) (hFloor₀ : 0 ≤ floor)
    (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ κ*D)
    {f γ L₀ conf amp bLog Csp kbar : ℝ} (KPic : ℕ)
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hf_ : 1 ≤ f) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L₀)))
    (hbar : 0 ≤ kbar) (hKconf : 32*κ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp)
    (hF0 : 32*(κ*D) ≤ f*(4*σh/((b-a)/(N:ℝ))))
    (hStep : (conf*L₀)*(4*σh) = Psch.step)
    (hLevels : ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      let h := step ((b-a)/(N:ℝ)) j.val
      let lev := 4*σh/h
      1 ≤ lev ∧ lev ≤ 2*D ∧ (conf*L₀)*h*Real.sqrt D ≤ Psch.step)
    (hProbe : ∀ (s : Site N) (hs : s.val < N),
      let H := step ((b-a)/(N:ℝ)) (capacity J s.val hs)
      let u := σa*H
      let TOL := σh/(8*H)
      let r := Real.sqrt u*(TOL/3)
      let CBank := (Real.log 5+1)/(Real.log 2/4)
      let CRadius := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)
      u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧
      u*k*D ≤ min (1/(32*conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)))
        ((1/32)/(8*bOrd)) ∧ u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*CRadius) ∧
      r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ TOL/3 ∧ u*r^2*L ≤ c)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {ca : ℝ} (hca : 0 < ca) (hη : 0 < eta) (hη1 : eta ≤ 1)
    {m Jp r : ℕ} (hmP : 0 < m) (hJp : 0 < Jp) (hr : 2*r^2 ≤ m)
    (hmargin : ca*eta*(m:ℝ) ≤ 1)
    {cPic cj cr kt r₀ rL : ℝ} (hr0 : 0 < r) (hL₁ : 2 ≤ conf*L₀)
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) amp ≤ cPic)
    (hKP : KPic = Nat.ceil (cPic*(conf*L₀)))
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hcj : 0 ≤ cj) (hcr : 0 ≤ cr) (hJcut : (1/2:ℝ)^Jp ≤ cj*eta*Real.sqrt eta)
    (hRcut : (1/2:ℝ)^r ≤ cr*Real.sqrt eta)
    (hCJ : cj*(amp+1/256) ≤ 1/256) (hCR : amp*cr ≤ 1/256)
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀) (hrL : 0 ≤ rL)
    (hLevelsEta : ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      (conf*L₀)*eta*step ((b-a)/(N:ℝ)) j.val*D ≤ Psch.step)
    (pad : Draw J (Fin (fullHorizonPaidCount m Jp) → E)) (n : ℕ)
    (εsc : ℝ)
    (hraw : ∀ t ∈ Icc a b, ENNReal.ofReal (Oracle.noiseVariance t) *
      (∫⁻ y, ENNReal.ofReal (‖score (Oracle.noiseVariance t) y - Oracle.physicalScore prior t y‖^2)
        ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) :
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let err := ENNReal.ofReal (εsc^2)
    let hf := (b-a)/(N:ℝ)
    let L₁ := conf*L₀
    let ell := Csp*L₁
    let p := Psch.amp*ell
    let Rt := candidateRetainedSet (N := N) (J := J) prior a b D κ f σh γ p ell KPic
    let np := fullHorizonPaidCount m Jp
    let ν := predictorTapeLaw (ι := ι) m Jp
    let dc := ENNReal.ofReal 2 ^ (-L₁)
    let ds := ENNReal.ofReal (Real.exp (-L₁/2))
    let w := ENNReal.ofReal (Real.exp 2)
    let eps := fun (j : Level J) => Real.sqrt (eta*(4*σh/step hf j.val))
    let PredGood := gridPredictorTapeGood (Jp := Jp) prior a b eta ca hmP hr oracle
      (fun _ j => eps j/1024) (fun _ j => eps j/256) (fun _ j => ENNReal.ofReal ((eps j/256)^2))
    let PG := fun s j => if Allowed N J s.val j.val then PredGood s j else univ
    let Good := retainedPredictorGood Rt PG
    let ch := Psch.step
    let fs := SelectedMargins.velCoeff f (160*κ)
    let u := forwardMomentsExp (1/32)
    ch ≤ 1 → forwardMomentsConst (1/32)*(32*κ+2*amp^2) ≤ kt → kt ≤ r₀^2 →
    ch ≤ forwardMomentsTauStar (1/32) →
    r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) → ch^2 ≤ u →
    ca*rL^2*ch ≤ 1/4 → ca*kt*ch ≤ u →
    kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 →
    8*((17+u)*kt)/(u/6) ≤ rL^2 → 2*(amp+1/256+3*fs) ≤ rL →
    63*fs*ch ≤ 1/2 → 2*(ch/ca)+2*(ca*(amp+1/256)^2*ch) ≤ 1 →
    2*(32*(1+1/(u/6))*(3*fs+1)*Real.sqrt (ca*ch)) ≤ 1/256 →
    let cPred := ENNReal.ofReal (L₁/((1/1024:ℝ)^2*eta*Psch.step))+
      (np:ℝ≥0∞)*w*ENNReal.ofReal (L₁/((1/256:ℝ)^2*eta*Psch.step))
    let BP := fun (_ : Site N) (j : Level J) =>
      (np:ℝ≥0∞)*(dc+ds)+ENNReal.ofReal (step hf j.val)*(cPred*err)
    let S := select (N := N) (J := J) (q := q) (uniformClock a b) hf σa σh oracle
    let P := analyticPanelGridLaw prior hC hm heta hab.le N
    let Dr := seededRound S (recordPredictorTape (N := N) (J := J) (ι := ι) (V := Fin np → E))
    let tape := Measure.infinitePi (fun _ : ℕ => (probeLaw (ι := ι) q).prod ν)
    (∀ s j,MeasurableSet (goodAtAdmissibleOnly Good s j)) ∧
    (∑ s : Site N,if s.val < N then rawVisitLaw Dr pad P tape n s (rawBadRow Dr (goodAtAdmissibleOnly Good) s) else 0) ≤
      ∑ s : Site N, if s.val < N then
        gaussianSiteSourceBudget J q prior oracle a b σa σh D κ tail k L c s+
        ∑ j : Level J, if Allowed N J s.val j.val then
          ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ell/2))+BP s j
          else 0
      else 0 := by
  intro oracle err hf L₁ ell p Rt np ν dc ds w eps PredGood PG Good ch fs u hOne hTubeConst hR₀Const
    hTimeConst hSpatialConst hQuadConst hTiltConst hGaussConst hRadiusTail hRadiusCut
    hRadiusAnchor hShortConst hShiftConst hLocConst cPred BP S P Dr tape
  have hOracle : Measurable oracle := Oracle.measurable_normalizedField hscore
  have hMSE : ∀ t ∈ Icc a b, (∫⁻ z,learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t) ≤ err :=
    fun t ht => (Oracle.normalized_score_error_lintegral prior score t).le.trans (hraw t ht)
  have hRt : ∀ (s : Site N) (j : Level J), MeasurableSet (Rt s j) := by
    intro s j
    by_cases hj : Allowed N J s.val j.val
    · let h := step hf j.val
      let lev := 4*σh/h
      have hh : 0 < h := step_pos (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) _
      have hstep' : (conf*L₀)*h*lev = Psch.step := by
        calc
          _ = (conf*L₀)*(4*σh) := by unfold lev; field_simp
          _ = _ := hStep
      obtain ⟨hl,hld,hlr⟩ := hLevels s j hj
      have H := confidence_source_retained_nominal prior (uniformClock a b s) h γ L₀ conf KPic
        (memLp_prior_of_nn_moment prior hm) Psch hh hγ hγₛ hl hld hD hκ hf_ ha haf hconf hL₀
        hstep' hlr hlog hbar hKconf hsp
      simpa only [Rt,candidateRetainedSet,ite_eq_left hj,candidateSourceSet] using H.1
    · simpa only [Rt,candidateRetainedSet,ite_eq_right hj,candidateSourceSet] using
        measurableSet_picardSourceStartingSet prior (uniformClock a b s) (κ*D)
          (f*(4*σh/step ((b-a)/(N:ℝ)) j.val))
  have hPG : ∀ s j,MeasurableSet (PG s j) := by
    intro s j
    by_cases hj : Allowed N J s.val j.val
    · simp only [PG,ite_eq_left hj]
      exact measurableSet_gridPredictorTapeGood prior a b eta ca hmP hr oracle hOracle _ _ _ s j
    · simp only [PG,ite_eq_right hj,MeasurableSet.univ]
  have hGood := measurableSet_retainedPredictorGood Rt hRt PG hPG
  refine ⟨measurableSet_goodAtAdmissibleOnly Good hGood,?_⟩
  have he := paper_seeded_clamped_raw_site_eq_exact (q := q) (σa := σa) (σh := σh) prior
    hC hm heta hab.le hN score hscore Good hGood pad n
  refine he.le.trans ?_
  exact paperExactHistory_badCount_of_common_margins hq prior hC hm heta hab hN hδ hb hσa hσh hκ hD
    hk hrate hbOrd hkD hFloor₀ hL hc hΘ KPic Psch hf_ hγ hγₛ ha haf hconf hL₀ hlog hbar hKconf
    hsp hF0 hStep hLevels hProbe oracle hOracle hca hη hη1 hmP hJp hr hmargin hr0 hL₁ hCP hKP
    hStencil hcj hcr hJcut hRcut hCJ hCR hkt hr₀ hrL hLevelsEta pad n err hMSE
    hOne hTubeConst hR₀Const hTimeConst hSpatialConst hQuadConst hTiltConst hGaussConst
    hRadiusTail hRadiusCut hRadiusAnchor hShortConst hShiftConst hLocConst

end SqrtDiffusion.NovemberGridPadding.SinglePath
