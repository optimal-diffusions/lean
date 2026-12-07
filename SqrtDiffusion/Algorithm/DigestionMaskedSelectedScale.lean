import SqrtDiffusion.Algorithm.DigestionMaskedRetainedPredictor
import SqrtDiffusion.Predictor.NovemberSelectedPredictorSource
import SqrtDiffusion.Predictor.NovemberSelectedPredictorMargins

/-! The selected literal zero-startup square-mesh predictor at the paper's scales: the
structural probabilistic bounds have no separate per-node assumptions;
the remaining gates are fixed constant choices and explicit clock MSEs. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Oracle SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 3000000 in
/-- The exact MSE budget for the selected step at epsilon = sqrt(η L).
The margins before the grid variables describe only absolute constants.
The start event is the same retained P1/P2 event as in the tape theorem. -/
theorem maskedTapeBad_selected_scale
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    (hLearned : Measurable learned)
    {Dprior s h η L L₁ D ch a f c cStart k kt r₀ rL cj cr γ τ FStart W : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hMoment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (hη : 0 < η) (hη₁ : η ≤ 1) (hL : 1 ≤ L) (hLD : L ≤ 2*D)
    (hL₁ : 2 ≤ L₁) (hD : 1 ≤ D)
    (ha : 0 ≤ a) (hf : 1 ≤ f) (hc : 0 < c) (hcStart : 0 < cStart) (hk : 0 ≤ k)
    (hkt : 1 ≤ kt) (hr₀ : 0 ≤ r₀) (hrL : 0 ≤ rL) (hcj : 0 ≤ cj) (hcr : 0 ≤ cr)
    (hγ : 0 < γ) (hτ : 0 < τ)
    (hStep : L₁*h*L = ch) (hDim : L₁*η*h*D ≤ ch)
    (hOne : ch ≤ 1)
    (hTubeConst : forwardMomentsConst cStart*(k+2*a^2) ≤ kt)
    (hR₀Const : kt ≤ r₀^2)
    (hTimeConst : ch ≤ forwardMomentsTauStar cStart)
    (hSpatialConst : r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuadConst : ch^2 ≤ forwardMomentsExp cStart)
    (hTiltConst : c*rL^2*ch ≤ 1/4)
    (hGaussConst : c*kt*ch ≤ forwardMomentsExp cStart)
    (hRadiusTail : kt+max 0 (1+Real.log (4/forwardMomentsExp cStart)) ≤
      forwardMomentsExp cStart*r₀^2/2)
    (hRadiusCut : 8*((17+forwardMomentsExp cStart)*kt)/(forwardMomentsExp cStart/6) ≤ rL^2)
    (hRadiusAnchor : 2*(a+1/256+3*f) ≤ rL)
    (hShortConst : 63*f*ch ≤ 1/2)
    (hShiftConst : 2*(ch/c)+2*(c*(a+1/256)^2*ch) ≤ 1)
    (hLocConst : 2*(32*(1+1/(forwardMomentsExp cStart/6))*(3*f+1)*Real.sqrt (c*ch)) ≤ 1/256)
    {m J r : ℕ} (hm : 0 < m) (hJ₀ : 0 < J) (hr : 0 < r) (hmr : 2*r^2 ≤ m)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hJ : (1/2:ℝ)^J ≤ cj*η*Real.sqrt η)
    (hR : (1/2:ℝ)^r ≤ cr*Real.sqrt η)
    (hCJ : cj*(a+1/256) ≤ 1/256) (hCR : a*cr ≤ 1/256)
    (hStart : (a*Real.sqrt L/(γ*τ))*elapsedTime h m J m ≤ Real.sqrt (η*L)/512)
    (retained : Set E) (hMeas : MeasurableSet retained)
    (hRet : ∀ z ∈ retained,
      PicardStartingCaps prior s z cStart (k*D) FStart W ∧
      ExactFlowP2 prior (s := s) hDprior hMoment hh z γ τ (a*Real.sqrt L) (f*L) ∧
      ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
        (exactCenteredDisplacement prior (s := s) hDprior hMoment hh.le z) (Icc 0 h)) :
    let M := (Channel.outputLaw prior s).restrict retained
    let d := learnedTapeData (J := J) s h η c hm hmr learned
    let N := fullHorizonPaidCount m J
    let ε := Real.sqrt (η*L)
    (M.prod (predictorTapeLaw m J))
      (MaskedPredictorData.badRun d prior (ε/1024) (ε/256) (ENNReal.ofReal ((ε/256)^2)) N) ≤
      ((∫⁻ z, learnedErrorSq prior learned s z ∂Channel.outputLaw prior s) /
        ENNReal.ofReal ((ε/1024)^2)) +
      ∑ i : Fin N, if d.mesh.startup ≤ i.val+1 then (ENNReal.ofReal 2 ^ (-L₁) + ENNReal.ofReal (Real.exp (-L₁/2)) +
        ENNReal.ofReal (Real.exp 2) *
          ((∫⁻ z, learnedErrorSq prior learned (MaskedPredictorData.queriedLevel d i.val) z
            ∂Channel.outputLaw prior (MaskedPredictorData.queriedLevel d i.val))/ENNReal.ofReal ((ε/256)^2))) else 0 := by
  dsimp only
  let ε := Real.sqrt (η*L)
  let u := forwardMomentsExp cStart
  have hL₀ : 0 ≤ L := by linarith
  have hL₁' : 1 ≤ L₁ := by linarith
  have hL₁p : 0 < L₁ := by linarith
  have hf₀ : 0 ≤ f := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have hu : 0 < u := forwardMomentsExp_pos hcStart
  have hch : 0 ≤ ch := by rw [← hStep]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA : 0 ≤ a*Real.sqrt L := by positivity
  have hF : 1 ≤ f*L := one_le_mul_of_one_le_of_one_le hf hL
  have hLh : h*L ≤ ch := by
    nlinarith only [hStep,mul_nonneg (sub_nonneg.mpr hL₁') (mul_nonneg hh.le hL₀)]
  have hh₁ : h ≤ 1 :=
    (show h ≤ ch by nlinarith only [hLh,mul_nonneg (sub_nonneg.mpr hL) hh.le]).trans hOne
  obtain ⟨hTime,hTube,hR₀,hSmall,hQuad,hTilt,hTrace⟩ :=
    tube_and_radial_selected hh hη hη₁ hL hLD hL₁' hD ha hk hr₀ hrL hc.le
      (p₀ := 1) (by norm_num) hcStart hStep hDim hOne hTubeConst hR₀Const hTimeConst
      hSpatialConst hQuadConst (by simpa only [mul_one] using hTiltConst) hGaussConst
  simp only [one_mul] at hTilt
  obtain ⟨hTail,hCut,hRBound⟩ :=
    localization_radial_cutoffs hD hu (show 0 ≤ kt by linarith) hr₀ hrL hRadiusAnchor
      hRadiusTail hRadiusCut
  obtain ⟨hShort,_,hFit,_⟩ :=
    selected_data_tolerances (m := m) hm hh hh₁ hη hη₁ hL ha hf₀ hch hcj hcr
      hLh hShortConst hJ hR hCJ hCR
  have hepsL : ε ≤ Real.sqrt L := by
    dsimp [ε]
    apply Real.sqrt_le_sqrt
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hη₁ hL₀
  have hAnchor₀ : ε/512+a*Real.sqrt L ≤ (a+1/256)*Real.sqrt L := by
    linarith only [hepsL,Real.sqrt_nonneg L,show (a+1/256)*Real.sqrt L=a*Real.sqrt L+Real.sqrt L/256 by ring]
  have hAnchor' : ε/512+a*Real.sqrt L+3*(f*L)*(h*ε) ≤ rL*Real.sqrt D := by
    have hLh' : h*L ≤ 1 := hLh.trans hOne
    have h3 : 3*(f*L)*(h*ε) ≤ (3*f)*Real.sqrt L := by
      calc
        _ = (3*f)*(h*L)*ε := by ring
        _ ≤ (3*f)*1*ε := by gcongr
        _ ≤ _ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hepsL (show 0 ≤ 3*f by positivity)
    have hs : Real.sqrt L ≤ 2*Real.sqrt D := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt hL₀,mul_pow,Real.sq_sqrt hD₀]
      nlinarith only [hLD,hD]
    have hC : 0 ≤ a+1/256+3*f := by positivity
    calc
      _ ≤ (a+1/256+3*f)*Real.sqrt L := by linarith only [hAnchor₀,h3]
      _ ≤ (a+1/256+3*f)*(2*Real.sqrt D) := mul_le_mul_of_nonneg_left hs hC
      _ ≤ _ := by linarith only [hRBound]
  have hShift := query_shift_selected hh hη hη₁ hc hL₁p hL₀ hch
    (show 0 ≤ ε/512+a*Real.sqrt L by positivity) hAnchor₀ hStep hShiftConst
  have hLoc₂ := localization_selected (κ := 2) hh.le hη.le hL hL₁p.le hc.le
    (show 0 < u/6 by positivity) (by norm_num) hf₀ (show f*L ≤ f*L by rfl)
    (R := rL*Real.sqrt D) hStep hLocConst
  have hLoc : 32*(1+1/(u/6))*Real.sqrt (c*η*h*L₁)*
      (3*(f*L)+Real.exp (-(u/6)*(rL*Real.sqrt D)^2/8)) ≤ ε/512 := by
    linarith only [hLoc₂,show (1:ℝ)/256*ε=ε/256 by ring]
  have hRLoc : 1 ≤ (17+u)*(kt*D) := by
    apply one_le_mul_of_one_le_of_one_le (by linarith only [hu])
    exact one_le_mul_of_one_le_of_one_le hkt hD
  have hhHalf : h ≤ 1/2 := by
    have HF := mul_le_mul_of_nonneg_right hF hh.le
    nlinarith only [HF, hShort]
  have hExp : Real.exp h ≤ 2 := by
    rw [← Real.exp_log (show (0:ℝ)<2 by norm_num)]
    apply Real.exp_le_exp.mpr
    have hLog := Real.log_two_gt_d9
    linarith only [hhHalf,hLog]
  have hCache : Real.exp h*(ε/1024) ≤ ε/512 := by
    linarith only [mul_le_mul_of_nonneg_right hExp (show 0 ≤ ε/1024 by positivity)]
  have ht₀ : elapsedTime h m J m ≤ h/2 := by
    rw [elapsedTime_startup_eq hm]
    have hpow : (1/2:ℝ)^J ≤ 1/2 := by
      rw [show J = (J-1)+1 by omega,pow_succ]
      have HP := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num) :
        (1/2:ℝ)^(J-1) ≤ 1) (by norm_num : (0:ℝ) ≤ 1/2)
      simpa only [one_mul] using HP
    linarith only [mul_le_mul_of_nonneg_left hpow hh.le]
  have hStartup : (a*Real.sqrt L/(γ*τ))*elapsedTime h m J m+ε/512 ≤ ε/256 := by
    linarith only [hStart]
  have hSMargin : (1+3*(f*L)*h)*(ε/256) ≤ 2*(ε/512)+ε/256 := by
    have H := mul_le_mul_of_nonneg_right hShort (show 0 ≤ ε/256 by positivity)
    nlinarith only [H,hε.le]
  have hBudget : 42*(elapsedTime h m J m*(ε/256)+
      h*(2*(ε/512)+ε/256+ε/512+a*Real.sqrt L*(1/2:ℝ)^r+ε/512)) ≤ h*ε := by
    have H := mul_le_mul_of_nonneg_right ht₀ (show 0 ≤ ε/256 by positivity)
    have HP := mul_le_mul_of_nonneg_left hFit hh.le
    nlinarith only [H,HP,mul_nonneg hh.le hε.le]
  have hTape := maskedTapeBad_measure_le_of_retained_p2 prior learned hLearned
    hDprior hMoment hh hη.le hc.le (by positivity : 0 < c*η*h) hm hr hmr
    hγ hτ hA hcStart (mul_nonneg hk hD₀)
    (one_le_mul_of_one_le_of_one_le hkt hD) (show 0 ≤ r₀*Real.sqrt D by positivity) hR₀ hF
    (show 0 ≤ h*ε by positivity) (show 0 ≤ ε/512 by positivity) (show 0 ≤ ε/256 by positivity)
    hTime hTube hSmall hQuad hTail hShort (show 0 ≤ ε/256 by positivity) hStartup hSMargin hBudget
    hCache hStencil hShift hTrace hAnchor' le_rfl hLoc
    (show 0 < ε/1024 by positivity) (show 0 < ε/256 by positivity)
    hL₁ hRLoc (show 0 ≤ rL*Real.sqrt D by positivity)
    hTilt hCut (by norm_num : (1:ℝ) < 2) hL₁p (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) ≤ 1) retained hMeas hRet
  have hG : Real.exp (1+1/(2*L₁)+1/2) ≤ Real.exp 2 := by
    apply Real.exp_le_exp.mpr
    have H := (div_le_iff₀ (show 0 < 2*L₁ by positivity)).2
      (show (1:ℝ) ≤ (1/2)*(2*L₁) by linarith only [hL₁'])
    linarith only [H]
  simp only [mul_one, show 2*(ε/512)=ε/256 by ring] at hTape
  refine hTape.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
  split
  · exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hG) le_rfl)
  · exact le_rfl

end SqrtDiffusion.Algorithm.Digestion
