import SqrtDiffusion.Algorithm.NovemberGridExpectedBad
import SqrtDiffusion.Algorithm.DigestionMaskedSelectedScale

/-! Actual masked predictor failures on the literal finite Picard set of an allowed
deterministic candidate. It replaces the retained-P1/P2 callback of the
global expected-count lemma by the exact source the global proof uses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N J : ℕ}
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 3200000 in
theorem maskedTapeBad_on_candidateRetainedSet
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    (hOracle : Measurable oracle)
    {Cprior a b η σh D κ f amp bLog Csp cPic conf L0 γ ca kbar : ℝ}
    (hC : 0 ≤ Cprior) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Cprior)
    (hab : a < b) (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1)
    (hD : 1 ≤ D) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hconf : 1 ≤ conf) (hL0 : 1 ≤ L0) (hL₁ : 2 ≤ conf*L0) (hc : 0 < ca)
    (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hbar : 0 ≤ kbar) (hkconf : 32*κ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L0)))
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) amp ≤ cPic)
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    {m Jp r : ℕ} (hm : 0 < m) (hJp₀ : 0 < Jp) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    {cj cr kt r₀ rL : ℝ} (hcj : 0 ≤ cj) (hcr : 0 ≤ cr)
    (hJp : (1/2:ℝ)^Jp ≤ cj*η*Real.sqrt η)
    (hfit : (1/2:ℝ)^r ≤ cr*Real.sqrt η)
    (hCJ : cj*(amp+1/256) ≤ 1/256) (hCR : amp*cr ≤ 1/256)
    (hStartup : amp*cj/γ ≤ 1/512)
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀) (hrL : 0 ≤ rL)
    (s : Site N) (j : Level J) (hAllowed : Allowed N J s.val j.val) :
    let h := step ((b-a)/(N:ℝ)) j.val
    let lev := 4*σh/h
    let L₁ := conf*L0
    let ell := Csp*L₁
    let ch := Psch.step
    let fs := SelectedMargins.velCoeff f (160*κ)
    let u := forwardMomentsExp (1/32)
    let clock := uniformClock a b s
    let _tau := min h (1/(Psch.amp*ell*D))
    let KPic := Nat.ceil (cPic*L₁)
    let Rt := candidateRetainedSet prior a b D κ f σh γ (Psch.amp*ell) ell KPic s j
    (1 ≤ lev) → (lev ≤ 2*D) →
    L₁*h*lev = ch → L₁*h*Real.sqrt D ≤ ch → L₁*η*h*D ≤ ch →
    ch ≤ 1 → forwardMomentsConst (1/32)*(32*κ+2*amp^2) ≤ kt → kt ≤ r₀^2 →
    ch ≤ forwardMomentsTauStar (1/32) →
    r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) → ch^2 ≤ u →
    ca*rL^2*ch ≤ 1/4 → ca*kt*ch ≤ u →
    kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 →
    8*((17+u)*kt)/(u/6) ≤ rL^2 → 2*(amp+1/256+3*fs) ≤ rL →
    63*fs*ch ≤ 1/2 → 2*(ch/ca)+2*(ca*(amp+1/256)^2*ch) ≤ 1 →
    2*(32*(1+1/(u/6))*(3*fs+1)*Real.sqrt (ca*ch)) ≤ 1/256 →
    let data := learnedTapeData (J := Jp) clock h η ca hm hr oracle
    let np := fullHorizonPaidCount m Jp
    let e := Real.sqrt (η*lev)
    (((Channel.outputLaw prior clock).restrict Rt).prod (predictorTapeLaw m Jp))
      (MaskedPredictorData.badRun data prior (e/1024) (e/256) (ENNReal.ofReal ((e/256)^2)) np) ≤
      (∫⁻ z, learnedErrorSq prior oracle clock z ∂Channel.outputLaw prior clock)/ENNReal.ofReal ((e/1024)^2)+
      ∑ i : Fin np, if data.mesh.startup ≤ i.val+1 then (ENNReal.ofReal 2 ^ (-L₁)+ENNReal.ofReal (Real.exp (-L₁/2))+
        ENNReal.ofReal (Real.exp 2)*
          ((∫⁻ z, learnedErrorSq prior oracle (MaskedPredictorData.queriedLevel data i.val) z
            ∂Channel.outputLaw prior (MaskedPredictorData.queriedLevel data i.val))/ENNReal.ofReal ((e/256)^2))) else 0 := by
  intro h lev L₁ ell ch fs u clock tau KPic Rt hl hld hStep hStepD hStepEta
    hOne hTubeConst hR₀Const hTimeConst hSpatialConst hQuadConst hTiltConst hGaussConst
    hRadiusTail hRadiusCut hRadiusAnchor hShortConst hShiftConst hLocConst data np e
  have hh : 0 < h := step_pos (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) _
  have hL₁' : 1 ≤ L₁ := by exact le_trans (by norm_num) hL₁
  have hCsp : 1 ≤ Csp := by
    have hz : 0 ≤ (5/4)*SelectedMargins.meshCoeff (1/32)*kbar := by
      unfold SelectedMargins.meshCoeff
      positivity
    linarith only [hz,hsp]
  have hTau : 0 < tau := by
    dsimp only [tau]
    have hEll : 0 < ell := mul_pos (zero_lt_one.trans_le hCsp) (zero_lt_one.trans_le hL₁')
    exact lt_min hh (one_div_pos.mpr (mul_pos (mul_pos Psch.amp_pos hEll) (zero_lt_one.trans_le hD)))
  have hfs : 1 ≤ fs := by unfold fs SelectedMargins.velCoeff; linarith only [hf,hκ]
  have hRt_eq : Rt = picardRetainedStart prior (picardSourceStartingSet prior clock (κ*D) (f*lev))
      clock h γ tau (Psch.amp*ell) ell (KPic+1) := by
    simp only [Rt,candidateRetainedSet,ite_eq_left hAllowed,candidateSourceSet]
    rfl
  have hMeas : MeasurableSet Rt := by
    rw [hRt_eq]
    exact (confidence_source_retained_nominal prior clock h γ L0 conf KPic
      (memLp_prior_of_nn_moment prior hmom) Psch hh hγ hγs hl hld hD hκ hf ha haf hconf hL0
      hStep hStepD hlog hbar hkconf hsp).1
  have hL₁p : 0 < L₁ := zero_lt_one.trans_le hL₁'
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hcp : 0 < Psch.amp*Csp := mul_pos Psch.amp_pos (zero_lt_one.trans_le hCsp)
  have hPara : (Psch.amp*Csp)*Psch.step ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left Psch.small.one (by norm_num : (0:ℝ) ≤ 4/5)
    linarith only [Psch.step_bound,H]
  have hRatio : h/tau ≤ 1/η := by
    unfold tau ell
    rw [show Psch.amp*(Csp*L₁) = (Psch.amp*Csp)*L₁ by ring]
    exact startup_ratio_selected hh hη hη1 hL₁p hD₀ hcp le_rfl hStepEta hPara
  have hStart : (amp*Real.sqrt lev/(γ*tau))*elapsedTime h m Jp m ≤ e/512 := by
    have hS := startup_selected (m := m) (J := Jp) hm hh hη (by linarith only [hl]) hTau hγ
      (show 0 ≤ amp*Real.sqrt lev by positivity) ha (show (0:ℝ)≤1 by norm_num)
      hcj (show amp*Real.sqrt lev ≤ amp*Real.sqrt lev from le_rfl) hRatio hJp
    simp only [mul_one] at hS
    exact hS.trans (by nlinarith only [mul_le_mul_of_nonneg_right hStartup (Real.sqrt_nonneg (η*lev))])
  refine maskedTapeBad_selected_scale (FStart := f*lev) (W := (160*κ)*D) prior oracle hOracle hC hmom hh hη hη1 hl hld
    hL₁ hD ha hfs hc (by norm_num) (by positivity : 0 ≤ 32*κ) hkt hr₀ hrL hcj hcr hγ hTau
    hStep hStepEta hOne hTubeConst hR₀Const hTimeConst hSpatialConst hQuadConst hTiltConst
    hGaussConst hRadiusTail hRadiusCut hRadiusAnchor hShortConst hShiftConst hLocConst
    hm hJp₀ hr0 hr hStencil hJp hfit hCJ hCR hStart Rt hMeas ?_
  intro z hz
  have hcsp : 0 < Csp := zero_lt_one.trans_le hCsp
  have hell : 1 ≤ Csp*L₁ := one_le_mul_of_one_le_of_one_le hCsp hL₁'
  obtain ⟨hp1,hp2,hsmooth⟩ := retainedSourceStart_predictor_inputs prior hC hmom z Psch
    hh hγ hγs hl hld hD hf hκ ha haf hL₁' hcsp hell hStep hStepD hlog hCP (hRt_eq ▸ hz)
  exact ⟨hp1,hp2,hsmooth (r+2)⟩

end SqrtDiffusion.Algorithm.Digestion
