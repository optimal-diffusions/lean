import SqrtDiffusion.Algorithm.NovemberPaperSelectedReadyEtaOne
import SqrtDiffusion.Algorithm.NovemberPaperCorrectorUniformReserve
import SqrtDiffusion.Predictor.NovemberSelectedPredictorMargins

/-! One local readiness implication for the actual stored paid row, uniform
through the full (0<η≤1) interval. All tape and analytic inputs are the
same ones already read by the literal good-set receiver. -/
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2400000 in
theorem paperPaidRow_ready_of_shared_local_margins {a b : ℝ}
    (hab : a < b) (hN : 0 < N) (k : Addr N J) (radiusOf : Addr N J → ℝ) (score : ℝ → V → V)
    (prior : Measure V) [IsProbabilityMeasure prior]
    {Dprior η ca ε L L₁ D ch amp f rL Cclip k₀ Fstart W kt r₀ cStart cp γ : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < η) (hη1 : η ≤ 1) (hca : 0 ≤ ca)
    (hL : 1 ≤ L) (hL₁ : 2 ≤ L₁) (hDim : 1 ≤ D) (hLD : L ≤ 2*D)
    (hAmp : 0 ≤ amp) (hf : 1 ≤ f) (hch : ch ≤ 1/2)
    {m Jp r : ℕ} (hm : 0 < m) (hJp : 0 < Jp) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    (hγ : 0 < γ) (hcStart : 0 < cStart) (hk₀ : 1 ≤ k₀)
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀) (hCclip : 0 < Cclip) (hcp : 0 < cp)
    (hRegRadius : 2*(3*f+amp+1/256) ≤ rL)
    (hTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4)
    (hFstart : Fstart ≤ f*L)
    (hClip : generalClipLower cStart amp f ≤ Cclip)
    (hClip1 : unitClipLower cStart f ≤ Cclip)
    {cj cr : ℝ} (hcj : 0 ≤ cj)
    (hJcut : (1/2:ℝ)^Jp ≤ cj*η*Real.sqrt η)
    (hRcut : (1/2:ℝ)^r ≤ cr*Real.sqrt η)
    (hFit : amp*cr ≤ 1/256) (hStartup : amp*cj/γ ≤ 1/256)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let h := gridPhysicalStep (N := N) a b k.2
    let s := uniformClock a b k.1
    let hh := gridPhysicalStep_pos hN hab k.2
    let e := Real.sqrt (η*L)
    let v := amp*Real.sqrt L
    let τ := min h (1/((cp*L₁)*D))
    let K := k₀*D
    let R := rL*Real.sqrt D
    let data := paperPaidRowData (a := a) (b := b) η ca (Jp := Jp) hm hr score k
    (L₁*h*L = ch) → (L₁*η*h*D ≤ ch) →
    (forwardMomentsConst cStart*(k₀+2*amp^2) ≤ kt) →
    (kt ≤ r₀^2) → (ch ≤ forwardMomentsTauStar cStart) →
    (r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart))) →
    (ch^2 ≤ forwardMomentsExp cStart) →
    (kt+max 0 (1+Real.log (4/(forwardMomentsExp cStart))) ≤ (forwardMomentsExp cStart)*r₀^2/2) →
    (8*((17+forwardMomentsExp cStart)*kt)/(forwardMomentsExp cStart/6) ≤ rL^2) →
    (8*K/cStart ≤ R^2) →
    (63*f*ch ≤ 1/2) → (cp*ch ≤ 1) →
    PicardStartingCaps prior s x.1 cStart K Fstart W →
    ExactFlowP2 prior (s := s) hDprior hmom hh x.1 γ τ v (f*L) →
    ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hDprior hmom hh.le x.1) (Icc 0 h) →
    x ∉ data.badRun prior (e/1024) (e/256) (ENNReal.ofReal ((e/256)^2)) (fullHorizonPaidCount m Jp) →
    radiusOf k = Cclip*e →
    (h*(Cclip*e)^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000)) →
    (paperPaidRowPlan hab hN η ca m Jp r hm hr radiusOf score).Ready prior a b η ε (2+L₁) k x := by
  intro h s hh e v τ K R data hstep hdim hTube hR₀ htime hsmall hquad
    hTail hCut hUnitCut hshort hpara hsource hp2 hsmooth hgood hRadEq henergy
  let Ktube := kt*D
  let R₀ := r₀*Real.sqrt D
  have hL₁' : 1 ≤ L₁ := by linarith only [hL₁]
  have hD0 : 0 < D := zero_lt_one.trans_le hDim
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hL1p : 0 < L₁ := zero_lt_one.trans_le hL₁'
  have hk₀' : 0 ≤ k₀ := zero_le_one.trans hk₀
  have hkt' : 0 ≤ kt := zero_le_one.trans hkt
  have hRLP : 0 ≤ rL := by linarith only [hRegRadius,hf,hAmp]
  have hu : 0 < forwardMomentsExp cStart := forwardMomentsExp_pos hcStart
  have hτ : 0 < τ := lt_min hh (one_div_pos.mpr (mul_pos (mul_pos hcp hL1p) hD0))
  have hOne : ch ≤ 1 := by linarith only [hch]
  obtain ⟨ht,htube,hkr,hs,hq,_,_⟩ := tube_and_radial_selected hh hη hη1 hL hLD hL₁' hDim
    hAmp hk₀' hr₀ hRLP (c := 0) (p₀ := 0) le_rfl le_rfl hcStart
    hstep hdim hOne hTube hR₀ htime hsmall hquad (by simp) (by simpa using hu.le)
  have hR₀' : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hKt' : 1 ≤ Ktube := one_le_mul_of_one_le_of_one_le hkt hDim
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hk₀ hDim
  obtain ⟨hTail',hCut',_⟩ := localization_radial_cutoffs hDim hu hkt' hr₀ hRLP hRLP hTail hCut
  have hhL : h*L ≤ ch := by
    nlinarith only [hstep,mul_le_mul_of_nonneg_right hL₁' (show 0 ≤ h*L by positivity)]
  have hh1 : h ≤ 1 := by nlinarith only [hhL,hOne,mul_le_mul_of_nonneg_left hL hh.le]
  have hsh : 21*(3*(f*L))*h ≤ 1/2 := by
    nlinarith only [hshort,mul_le_mul_of_nonneg_left hhL (show 0 ≤ 63*f by positivity)]
  have hCache : Real.exp h*(e/1024) ≤ e/256 := by
    have hExp : Real.exp h ≤ 4 := (Real.exp_le_exp.mpr hh1).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
    nlinarith only [mul_le_mul_of_nonneg_right hExp (Real.sqrt_nonneg (η*L))]
  have hFit' : v*(1/2:ℝ)^r ≤ e/256 := by
    have hv := mul_le_mul_of_nonneg_left hRcut (show 0 ≤ v by dsimp [v]; positivity)
    have heq : v*(cr*Real.sqrt η) = (amp*cr)*e := by
      dsimp only [v,e]
      rw [Real.sqrt_mul hη.le]
      ring
    refine (hv.trans_eq heq).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hFit (Real.sqrt_nonneg (η*L))]
  have hRatio : h/τ ≤ 1/η :=
    startup_ratio_selected hh hη hη1 hL1p hD0 hcp le_rfl hdim hpara
  have hStart : (v/(γ*τ))*elapsedTime h m Jp m ≤ e/256 := by
    have H := startup_selected (m := m) (J := Jp) hm hh hη hL0.le hτ hγ
      (show 0 ≤ v by dsimp [v]; positivity) hAmp (show (0:ℝ)≤1 by norm_num)
      hcj (show v ≤ amp*Real.sqrt L from le_rfl) hRatio hJcut
    simp only [mul_one] at H
    exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hStartup (Real.sqrt_nonneg (η*L))])
  have he : 0 < e := Real.sqrt_pos.mpr (mul_pos hη hL0)
  have hPos : 0 < radiusOf k := hRadEq ▸ mul_pos hCclip he
  have hEnergy : h*(radiusOf k)^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000) := by
    rw [hRadEq]
    exact henergy
  by_cases hηlt : η < 1
  · exact paperPaidRow_ready_of_selected_good_tape hab hN k radiusOf score prior hDprior hmom hη hηlt hca
      hL hL₁ hDim hLD hAmp hf hch hm hJp hr0 hr hγ hτ hcStart (zero_le_one.trans hK)
      hKt' hR₀' hkr hTail' hStencil hRegRadius hTilt le_rfl hCut' hClip hPos x hstep hdim hh1
      ht htube hs hq hsh hCache hFit' hStart hsource hp2 hsmooth hgood hRadEq.ge hEnergy
  · have hηeq : η = 1 := le_antisymm hη1 (le_of_not_gt hηlt)
    subst η
    have hsource' : PicardStartingCaps prior s x.1 cStart K (f*L) W :=
      ⟨hsource.trace,hsource.frob.trans hFstart,hsource.fourth,hsource.eulerInt,hsource.eulerExp⟩
    have hRad1 : 2*(3*f+1/256) ≤ rL := by linarith only [hRegRadius,hAmp]
    exact paperPaidRow_ready_eta_one_of_selected_good_tape hab hN k radiusOf score prior
      hL hL₁ hDim hLD hf hch hm hr hcStart hK hRad1 hTilt hUnitCut hClip1 hPos x
      hstep (by simpa only [mul_one] using hdim) hh1 hsource'
      (by simpa only [data,e,one_mul] using hgood)
      (by simpa only [e,one_mul] using hRadEq.ge)
      (by simpa only [mul_one] using hEnergy)

end SqrtDiffusion.NovemberGridPadding.SinglePath
