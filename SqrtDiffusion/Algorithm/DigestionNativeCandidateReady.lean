import SqrtDiffusion.Algorithm.DigestionNativeGoodOverflow
import SqrtDiffusion.Algorithm.DigestionNativeReady
import SqrtDiffusion.Algorithm.DigestionMaskedCandidateBudget
import SqrtDiffusion.Algorithm.NovemberPaperCorrectorUniformReserve

/-! At a single genuinely admissible retained address, the analytic
Picard inputs and deterministic margins assemble the actual coherent
good-label E.2 comparison. No stochastic local row premise remains. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
open SqrtDiffusion.Corrector.November
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local instance nativeCandidateAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by unfold Allowed; infer_instance

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1800000 in
theorem ProgramConfig.nativeCandidate_hellinger (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hJ : 0 < c.Jp)
    (hr0 : 0 < c.r) (hr : 2*c.r^2 ≤ c.m)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hScore : Measurable (Function.uncurry score))
    {Dprior D κ f γ L₀ conf amp bLog Csp kbar cPic kj kr kt r₀ rL : ℝ}
    (hC : 0 ≤ Dprior)
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hca : 0 ≤ c.Ca⁻¹)
    (hσ : 0 < c.sigma) (hEll : 2 ≤ c.ell)
    (hClip0 : 0 < c.Cclip) (htiny : 16*c.Cclip^2*c.sigma*c.ell ≤ 1/128)
    (hD : 1 ≤ D) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hAmp : 0 ≤ amp) (hAmp' : amp ≤ 1/360)
    (hL₁ : 2 ≤ conf*L₀)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L₀)))
    (hkbar : 0 ≤ kbar)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp)
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) amp ≤ cPic)
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hStencil : 8*(c.r:ℝ)^2 ≤ γ*(c.m:ℝ))
    (hkj : 0 ≤ kj)
    (hjCut : (1/2:ℝ)^c.Jp ≤ kj*c.eta*Real.sqrt c.eta)
    (hrCut : (1/2:ℝ)^c.r ≤ kr*Real.sqrt c.eta)
    (hStart : amp*kj/γ ≤ 1/512) (hFit : amp*kr ≤ 1/256)
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀)
    (s : Site N) (j : Level J) (hAllowed : Allowed N J s.val j.val)
    (l : VisitLabels d) :
    let k : Addr N J := (s,j)
    let h := c.stepAt N j
    let hh := c.stepAt_pos hab hN j
    let t := uniformClock c.a c.b s
    let L := 4*c.sigma/h
    let L₁ := conf*L₀
    let ℓ := Csp*L₁
    let KPic := Nat.ceil (cPic*L₁)
    let lev := fun (_s : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/c.stepAt N j))
    let ch := Psch.step
    let F := SelectedMargins.velCoeff f (160*κ)
    let u := forwardMomentsExp (1/32)
    let Rt := candidateRetainedSet (N := N) (J := J) prior c.a c.b D κ f c.sigma γ
      (Psch.amp*ℓ) ℓ KPic
    let Q := (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius h) h hh.le
    let : IsMarkovKernel Q :=
      (c.readyAt hm hr k).paidKernel_isMarkov c.order score hScore c.eta (c.localRadius h) h hh.le
    1 ≤ L → L ≤ 2*D → L₁*h*L = ch → L₁*h*Real.sqrt D ≤ ch → L₁*c.eta*h*D ≤ ch →
    ch ≤ 1/2 → forwardMomentsConst (1/32)*(32*κ+2*amp^2) ≤ kt → kt ≤ r₀^2 →
    ch ≤ forwardMomentsTauStar (1/32) →
    r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) → ch^2 ≤ u →
    kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 →
    8*((17+u)*kt)/(u/6) ≤ rL^2 →
    2*(3*F+amp+1/256) ≤ rL → 4*Real.exp 2*rL^2*ch ≤ 1/4 →
    63*F*ch ≤ 1/2 → generalClipLower (1/32) amp F ≤ c.Cclip →
    l.1 ∈ Rt s j →
    l ∈ c.predictorCoherentGood hm hr prior score (fun s j => lev s j/1024)
      (fun s j => lev s j/256) (fun s j => ENNReal.ofReal ((lev s j/256)^2)) s j →
    ∀ M : ℝ, 0 ≤ M →
      rowScore (panelTrAll prior hC hmom hη.le c.b)
        (posteriorScoreError prior (Oracle.normalizedField score)) t (t+h) l.1 ≤ ENNReal.ofReal M →
      squaredHellinger (reverseTransitionKernel (a := t) (b := t+h)
        prior hC hmom hη.le (le_add_of_nonneg_right hh.le) l.1) (Q l) ≤
      (90*Real.exp 1*(4*c.Cclip^2*c.sigma*(16:ℝ)^(-(2+L₁)))+4*(2:ℝ)^(-c.ell))+
        (4*(1+c.eta)^2/c.eta)*M := by
  intro k h hh t L L₁ ℓ KPic lev ch F u Rt Q hQ hL hLD hStep hStepD hStepη hch hTube
    hRad hTime hSpace hQuad hTail hCut hAnchor hTilt hShort hClip hRet hGood M hM hMSE
  let e := Real.sqrt (c.eta*L)
  let τ := min h (1/(Psch.amp*ℓ*D))
  let a := amp*Real.sqrt L
  have hL₁' : 1 ≤ L₁ := by linarith only [hL₁]
  have hL₁₀ : 0 < L₁ := zero_lt_one.trans_le hL₁'
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hCsp : 1 ≤ Csp := by
    have hz : 0 ≤ (5/4)*SelectedMargins.meshCoeff (1/32)*kbar := by
      unfold SelectedMargins.meshCoeff
      positivity
    linarith only [hz,hsp]
  have hell : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le hCsp hL₁'
  have hF : 1 ≤ F := by unfold F SelectedMargins.velCoeff; linarith only [hf,hκ]
  have hrL : 0 ≤ rL := by linarith only [hF,hAmp,hAnchor]
  have hτ : 0 < τ := lt_min hh (one_div_pos.mpr
    (mul_pos (mul_pos Psch.amp_pos (zero_lt_one.trans_le hell)) hD0))
  have hu : 0 < u := forwardMomentsExp_pos (by norm_num)
  have hRt_eq : Rt s j = picardRetainedStart prior
      (picardSourceStartingSet prior t (κ*D) (f*L)) t h γ τ (Psch.amp*ℓ) ℓ (KPic+1) := by
    simp only [Rt,candidateRetainedSet,ite_eq_left hAllowed,candidateSourceSet]
    rfl
  obtain ⟨hp1,hp2,hSmooth⟩ := retainedSourceStart_predictor_inputs prior hC hmom l.1 Psch hh
    hγ hγs hL hLD hD hf hκ hAmp hAmp' hL₁' (zero_lt_one.trans_le hCsp) hell
    hStep hStepD hlog hCP (hRt_eq ▸ hRet)
  obtain ⟨ht,htube,hkr,hs,hq,_,_⟩ := tube_and_radial_selected hh hη hη1 hL hLD hL₁' hD
    hAmp (show 0 ≤ 32*κ by positivity) hr₀ hrL (c := 0) (p₀ := 0) le_rfl le_rfl (by norm_num)
    hStep hStepη (hch.trans (by norm_num)) hTube hRad hTime hSpace hQuad (by simp) (by rw [zero_mul,zero_mul]; exact hu.le)
  obtain ⟨hTail',hCut',_⟩ := localization_radial_cutoffs hD hu (zero_le_one.trans hkt)
    hr₀ hrL hrL hTail hCut
  have hH : h ≤ 1 := by
    have H := mul_le_mul_of_nonneg_right hL₁' (show 0 ≤ h*L by positivity)
    have H' := mul_le_mul_of_nonneg_left hL hh.le
    nlinarith only [hStep,hch,H,H']
  have hhh : 21*(3*(F*L))*h ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_right hL₁' (show 0 ≤ h*L by positivity)
    have H' : h*L ≤ ch := by nlinarith only [hStep,H]
    nlinarith only [hShort,mul_le_mul_of_nonneg_left H' (show 0 ≤ 63*F by positivity)]
  have hHalf : h ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hF hL) hh.le
    nlinarith only [hhh,H]
  have hE : Real.exp h ≤ 2 := by
    rw [← Real.exp_log (show (0:ℝ)<2 by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith only [hHalf,Real.log_two_gt_d9])
  have hCache : Real.exp h*(e/1024) ≤ e/512 := by
    linarith only [mul_le_mul_of_nonneg_right hE (show 0 ≤ e/1024 by positivity)]
  have hKp : 0 < Psch.amp*Csp := mul_pos Psch.amp_pos (zero_lt_one.trans_le hCsp)
  have hPara : Psch.amp*Csp*ch ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left Psch.small.one (by norm_num : (0:ℝ) ≤ 4/5)
    linarith only [Psch.step_bound,H]
  have hRatio : h/τ ≤ 1/c.eta := by
    dsimp only [τ,ℓ]
    rw [show Psch.amp*(Csp*L₁) = (Psch.amp*Csp)*L₁ by ring]
    exact startup_ratio_selected hh hη hη1 hL₁₀ hD0 hKp le_rfl hStepη hPara
  have hST : (a/(γ*τ))*elapsedTime h c.m c.Jp c.m ≤ e/512 := by
    have H := startup_selected (m := c.m) (J := c.Jp) hm hh hη
      (zero_le_one.trans hL) hτ hγ (show 0 ≤ a by positivity) hAmp
      (show (0:ℝ)≤1 by norm_num) hkj (show a ≤ amp*Real.sqrt L from le_rfl) hRatio hjCut
    simp only [mul_one] at H
    exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hStart (Real.sqrt_nonneg (c.eta*L))])
  have hFitted : a*(1/2:ℝ)^c.r ≤ e/256 := by
    calc
      _ ≤ a*(kr*Real.sqrt c.eta) := mul_le_mul_of_nonneg_left hrCut (by positivity)
      _ = (amp*kr)*e := by unfold a e; rw [Real.sqrt_mul hη.le]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hFit (Real.sqrt_nonneg (c.eta*L))]
  obtain ⟨hInt,hOver⟩ := c.nativeGood_overflow hab hN hm hJ hr0 hr prior score
    hC hmom hη hη1 hca hL₁ hD hAmp hF hch hγ hτ (by norm_num)
    (show 0 ≤ 32*κ*D by positivity) (one_le_mul_of_one_le_of_one_le hkt hD)
    (show 0 ≤ r₀*Real.sqrt D by positivity) hkr hTail' hStencil hAnchor hTilt hCut' hClip0 hClip
    s j l hL hLD hStep hStepη hH ht htube hs hq hhh hCache hFitted hST hp1 hp2
    (hSmooth (c.r+2)) hGood
  exact c.addressedNativeRow_hellinger hab hN hm hr prior score hScore hC hmom hη hη1
    hσ.le hEll hClip0.le htiny k hAllowed.2 l hInt hOver M hM hMSE

end SqrtDiffusion.Algorithm.Digestion
