import SqrtDiffusion.Predictor.NovemberSelectedPredictorConstants

/-! Quantitative common-reserve version of the selected predictor margins.
Both starting caps grow with the same confidence; the step need only
shrink quadratically, as allowed by the joint schedule. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
open SqrtDiffusion.Posterior

theorem selected_predictor_margins_at_quadratic_reserve
    {a F c cStart K : ℝ}
    (ha : 0 ≤ a) (hF : 1 ≤ F) (hc : 0 < c) (hcStart : 0 < cStart) (hK : 0 ≤ K) :
    let u := forwardMomentsExp cStart
    ∃ kt₀ r₀₀ rL₀ ρ : ℝ, 1 ≤ kt₀ ∧ 0 ≤ r₀₀ ∧ 0 ≤ rL₀ ∧ 0 < ρ ∧
      ∀ {C f k ch : ℝ}, 1 ≤ C → 1 ≤ f → f ≤ C*F → k ≤ C*K →
        0 < ch → ch ≤ ρ/C^2 →
        let kt := C*kt₀
        let r₀ := C*r₀₀
        let rL := C*rL₀
        ch ≤ 1 ∧ forwardMomentsConst cStart*(k+2*a^2) ≤ kt ∧ kt ≤ r₀^2 ∧
        ch ≤ forwardMomentsTauStar cStart ∧
        r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) ∧ ch^2 ≤ u ∧
        c*rL^2*ch ≤ 1/4 ∧ c*kt*ch ≤ u ∧
        kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 ∧
        8*((17+u)*kt)/(u/6) ≤ rL^2 ∧ 2*(a+1/256+3*f) ≤ rL ∧
        63*f*ch ≤ 1/2 ∧ 2*(ch/c)+2*(c*(a+1/256)^2*ch) ≤ 1 ∧
        2*(32*(1+1/(u/6))*(3*f+1)*Real.sqrt (c*ch)) ≤ 1/256 := by
  intro u
  have hu : 0 < u := forwardMomentsExp_pos hcStart
  obtain ⟨kt₀,r₀₀,rL₀,ρ,hkt,hr₀₀,hrL₀,hρ,_,hOne,hTube,hR₀,hTime,hSpatial,hQuad,
    hTilt,hGauss,hRadiusTail,hRadiusCut,hAnchor,hShort,hShift,hLoc⟩ :=
    exists_predictor_fixed_constants ha hF hc hcStart hK (by norm_num : (0:ℝ)<1)
  refine ⟨kt₀,r₀₀,rL₀,ρ,hkt,hr₀₀,hrL₀,hρ,?_⟩
  intro C f k ch hC _hf hfC hkC hch hReserve kt r₀ rL
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hC1 : 1 ≤ C^2 := one_le_pow₀ hC
  have hC2 : C ≤ C^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hC hC0.le]
  have hChC2 := (le_div_iff₀ (sq_pos_of_pos hC0)).mp hReserve
  have hChC : ch*C ≤ ρ :=
    (mul_le_mul_of_nonneg_left hC2 hch.le).trans hChC2
  have hCh : ch ≤ ρ := by
    nlinarith only [hChC,mul_le_mul_of_nonneg_left hC hch.le]
  have hKt : 0 ≤ kt₀ := zero_le_one.trans hkt
  have hTubeC : forwardMomentsConst cStart*(k+2*a^2) ≤ kt := by
    have hcK : k+2*a^2 ≤ C*(K+2*a^2) := by
      nlinarith only [hkC,mul_le_mul_of_nonneg_right hC (sq_nonneg a)]
    calc
      _ ≤ forwardMomentsConst cStart*(C*(K+2*a^2)) :=
        mul_le_mul_of_nonneg_left hcK (forwardMomentsConst_pos cStart).le
      _ = C*(forwardMomentsConst cStart*(K+2*a^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTube hC0.le
  have hR₀C : kt ≤ r₀^2 := by
    change C*kt₀ ≤ (C*r₀₀)^2
    nlinarith only [mul_le_mul_of_nonneg_left hR₀ hC0.le,
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg r₀₀)]
  have hSpaceC : r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) := by
    have H := mul_le_mul_of_nonneg_left hChC hr₀₀
    change (C*r₀₀)*ch ≤ _
    nlinarith only [H,hSpatial]
  have hTiltC : c*rL^2*ch ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_left hChC2 (show 0 ≤ c*rL₀^2 by positivity)
    change c*(C*rL₀)^2*ch ≤ _
    nlinarith only [H,hTilt]
  have hGaussC : c*kt*ch ≤ u := by
    have H := mul_le_mul_of_nonneg_left hChC (show 0 ≤ c*kt₀ by positivity)
    change c*(C*kt₀)*ch ≤ _
    nlinarith only [H,hGauss]
  let Q := max 0 (1+Real.log (4/u))
  have hQ : 0 ≤ Q := le_max_left _ _
  have hTailC : kt+Q ≤ u*r₀^2/2 := by
    change C*kt₀+Q ≤ u*(C*r₀₀)^2/2
    calc
      _ ≤ C^2*(kt₀+Q) := by
        nlinarith only [mul_le_mul_of_nonneg_right hC2 hKt,mul_le_mul_of_nonneg_right hC1 hQ]
      _ ≤ C^2*(u*r₀₀^2/2) := mul_le_mul_of_nonneg_left hRadiusTail (sq_nonneg _)
      _ = _ := by ring
  have hCutC : 8*((17+u)*kt)/(u/6) ≤ rL^2 := by
    change 8*((17+u)*(C*kt₀))/(u/6) ≤ (C*rL₀)^2
    calc
      _ = C*(8*((17+u)*kt₀)/(u/6)) := by ring
      _ ≤ C*rL₀^2 := mul_le_mul_of_nonneg_left hRadiusCut hC0.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hC2 (sq_nonneg rL₀)]
  have hAncC : 2*(a+1/256+3*f) ≤ rL := by
    have hMult := mul_le_mul_of_nonneg_left hAnchor hC0.le
    have H := mul_le_mul_of_nonneg_right hC (show 0 ≤ a+1/256 by positivity)
    change 2*(a+1/256+3*f) ≤ C*rL₀
    nlinarith only [H,hMult,hfC]
  have hShortC : 63*f*ch ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_right hfC hch.le
    have H' := mul_le_mul_of_nonneg_left hChC (show 0 ≤ F by linarith only [hF])
    nlinarith only [H,H',hShort]
  have hShiftC : 2*(ch/c)+2*(c*(a+1/256)^2*ch) ≤ 1 := by
    have h1 := div_le_div_of_nonneg_right hCh hc.le
    have h2 := mul_le_mul_of_nonneg_left hCh (show 0 ≤ c*(a+1/256)^2 by positivity)
    linarith only [h1,h2,hShift]
  have hSqrt : C*Real.sqrt (c*ch) ≤ Real.sqrt (c*ρ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ c*ch),Real.sq_sqrt (by positivity : 0 ≤ c*ρ)]
    nlinarith only [mul_le_mul_of_nonneg_left hChC2 hc.le]
  have hFF : 3*f+1 ≤ C*(3*F+1) := by nlinarith only [hfC,hC]
  have hLocC : 2*(32*(1+1/(u/6))*(3*f+1)*Real.sqrt (c*ch)) ≤ 1/256 := by
    have he := mul_le_mul_of_nonneg_right hFF (Real.sqrt_nonneg (c*ch))
    have hf0 : 0 ≤ 3*F+1 := by linarith only [hF]
    have he' := mul_le_mul_of_nonneg_left hSqrt hf0
    have hProd : (3*f+1)*Real.sqrt (c*ch) ≤ (3*F+1)*Real.sqrt (c*ρ) := by
      linarith only [he,he']
    have H := mul_le_mul_of_nonneg_left hProd
      (show 0 ≤ 2*(32*(1+1/(u/6))) by positivity)
    nlinarith only [H,hLoc]
  exact ⟨hCh.trans hOne,hTubeC,hR₀C,hCh.trans hTime,hSpaceC,
    (pow_le_pow_left₀ hch.le hCh 2).trans hQuad,hTiltC,hGaussC,hTailC,hCutC,hAncC,
    hShortC,hShiftC,hLocC⟩

end SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
