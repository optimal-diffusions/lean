import SqrtDiffusion.Predictor.NovemberSelectedPredictorUniformReserve
import SqrtDiffusion.Algorithm.NovemberPaperCorrectorUniformReserve

/-! One positive reserve, fixed before confidence is chosen, supplies
all common retained predictor and corrector constants for the
manuscript's literal confidence-dependent P1 gates. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
open SqrtDiffusion.Posterior SqrtDiffusion.Corrector.November

abbrev velocityCapAtConfidence (C : ℝ) : ℝ :=
  SelectedMargins.velCoeff (32*(16+C)) (160*(16+C))

structure PaperCommonLocalMargins (ca amp C ch kt r₀ rL Cclip : ℝ) : Prop where
  kt_one : 1 ≤ kt
  r0_nonneg : 0 ≤ r₀
  rL_nonneg : 0 ≤ rL
  clip_pos : 0 < Cclip
  step_one : ch ≤ 1
  tube : forwardMomentsConst (1/32)*(32*(16+C)+2*amp^2) ≤ kt
  radialSquare : kt ≤ r₀^2
  forwardTime : ch ≤ forwardMomentsTauStar (1/32)
  spatial : r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp (1/32)))
  quad : ch^2 ≤ forwardMomentsExp (1/32)
  predictorTilt : ca*rL^2*ch ≤ 1/4
  predictorGauss : ca*kt*ch ≤ forwardMomentsExp (1/32)
  radiusTail : kt+max 0 (1+Real.log (4/forwardMomentsExp (1/32))) ≤ forwardMomentsExp (1/32)*r₀^2/2
  radiusCut : 8*((17+forwardMomentsExp (1/32))*kt)/(forwardMomentsExp (1/32)/6) ≤ rL^2
  radiusAnchor : 2*(amp+1/256+3*velocityCapAtConfidence C) ≤ rL
  short : 63*velocityCapAtConfidence C*ch ≤ 1/2
  shift : 2*(ch/ca)+2*(ca*(amp+1/256)^2*ch) ≤ 1
  localized : 2*(32*(1+1/(forwardMomentsExp (1/32)/6))*(3*velocityCapAtConfidence C+1)*
    Real.sqrt (ca*ch)) ≤ 1/256
  generalClip : generalClipLower (1/32) amp (velocityCapAtConfidence C) ≤ Cclip
  unitClip : unitClipLower (1/32) (velocityCapAtConfidence C) ≤ Cclip
  physicalTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4
  physicalEnergy : ∀ {L₀ h L η : ℝ}, 1 ≤ L₀ → 0 ≤ L → 0 < η → C*L₀*h*L = ch →
    h*(Cclip*Real.sqrt (η*L))^2/(2*η) ≤ boundedLossEnergyThreshold (Real.exp (-(C*L₀))/1000)

theorem paper_common_local_reserve {amp ca : ℝ} (ha : 0 ≤ amp) (hca : 0 < ca) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C ch : ℝ}, 1 ≤ C → 0 < ch → ch ≤ ρ/C^2 →
      ∃ kt r₀ rL Cclip : ℝ, PaperCommonLocalMargins ca amp C ch kt r₀ rL Cclip := by
  obtain ⟨kt₀,r₀₀,rL₀,ρp,hkt₀,hr₀₀,hrL₀,hρp,hPred⟩ :=
    selected_predictor_margins_at_quadratic_reserve
      (F := 44064) (K := 544) ha (by norm_num) hca (by norm_num : (0:ℝ)<1/32) (by norm_num)
  obtain ⟨B,ρc,hB,hρc,hCorr⟩ := paper_corrector_uniform_reserve
    (F := 44064) (rL₀ := rL₀) (rate := 1) ha (by norm_num)
    (by norm_num : (0:ℝ)<1/32) (by norm_num)
  let ρ := min ρp ρc
  refine ⟨ρ,lt_min hρp hρc,?_⟩
  intro C ch hC hch hReserve
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let fV := velocityCapAtConfidence C
  let k := 32*(16+C)
  have hf : 1 ≤ fV := by unfold fV velocityCapAtConfidence SelectedMargins.velCoeff; linarith only [hC]
  have hF : fV ≤ C*44064 := by unfold fV velocityCapAtConfidence SelectedMargins.velCoeff; linarith only [hC]
  have hk : k ≤ C*544 := by unfold k; linarith only [hC]
  have hRp : ch ≤ ρp/C^2 := hReserve.trans
    (div_le_div_of_nonneg_right (min_le_left ρp ρc) (sq_nonneg C))
  have hRc : ch ≤ ρc/C^2 := hReserve.trans
    (div_le_div_of_nonneg_right (min_le_right ρp ρc) (sq_nonneg C))
  obtain ⟨hOne,hTube,hR₀,htime,hspace,hquad,htilt,hgauss,hTail,hCut,hAnchor,hShort,hShift,hLoc⟩ :=
    hPred hC hf hF hk hch hRp
  obtain ⟨hClip,hClip1,hTilt,hEnergy⟩ := hCorr hC hf hF hch hRc
  refine ⟨C*kt₀,C*r₀₀,C*rL₀,B*C,?_⟩
  refine ⟨one_le_mul_of_one_le_of_one_le hC hkt₀,mul_nonneg hC0.le hr₀₀,
    mul_nonneg hC0.le hrL₀,mul_pos hB hC0,hOne,hTube,hR₀,htime,hspace,hquad,htilt,hgauss,
    hTail,hCut,hAnchor,hShort,hShift,hLoc,hClip,hClip1,?_,?_⟩
  · simpa only [mul_comm C rL₀] using hTilt
  · intro L₀ h L η hL₀ hL hη hStep
    simpa only [one_mul] using hEnergy hL₀ hL hη hStep

end SqrtDiffusion.NovemberGridPadding.SinglePath
