import SqrtDiffusion.Algorithm.NovemberPaperCommonLocalMargins
import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! Decouple the late numerical confidence from the physical selector/row
reserve. Shrinking a true local step needs no changes to any conditional
moment, stencil, radial cutoff, or clipping threshold. -/
noncomputable section
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Posterior
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

def shrinkPaperSchedule {f w c k a b Csp step : ℝ}
    (P : PaperSchedule f w c k a b Csp) (hs : 0 < step) (hsm : step ≤ P.step)
    (hCsp : 0 ≤ Csp) : PaperSchedule f w c k a b Csp :=
  { P with
    step := step
    step_pos := hs
    step_bound := (mul_le_mul_of_nonneg_left hsm (mul_nonneg P.amp_pos.le hCsp)).trans P.step_bound }

set_option maxHeartbeats 700000 in
theorem paperCommonLocalMargins_shrink {ca amp C ch₀ ch kt r₀ rL Cclip : ℝ}
    (H : PaperCommonLocalMargins ca amp C ch₀ kt r₀ rL Cclip)
    (hca : 0 < ca) (hC : 1 ≤ C) (hch : 0 < ch) (hle : ch ≤ ch₀) :
    PaperCommonLocalMargins ca amp C ch kt r₀ rL Cclip := by
  have hch₀ : 0 < ch₀ := hch.trans_le hle
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hf : 0 ≤ velocityCapAtConfidence C := by
    unfold velocityCapAtConfidence velCoeff
    linarith only [hC]
  have hc₁ : 0 < forwardMomentsExp (1/32) / 6 := by
    have H := forwardMomentsExp_pos (show (0:ℝ)<1/32 by norm_num)
    positivity
  refine ⟨H.kt_one,H.r0_nonneg,H.rL_nonneg,H.clip_pos,hle.trans H.step_one,H.tube,H.radialSquare,
    hle.trans H.forwardTime,?_,?_,?_,?_,H.radiusTail,H.radiusCut,H.radiusAnchor,?_,?_,?_,
    H.generalClip,H.unitClip,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hle H.r0_nonneg).trans H.spatial
  · exact (pow_le_pow_left₀ hch.le hle 2).trans H.quad
  · exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans H.predictorTilt
  · exact (mul_le_mul_of_nonneg_left hle (by have := H.kt_one; positivity)).trans H.predictorGauss
  · exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans H.short
  · refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hca.le)
      (by norm_num)) ?_).trans H.shift
    gcongr
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hca.le)) (by positivity)) (by norm_num)).trans
      H.localized
  · exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans H.physicalTilt
  · intro L₀ h L η hL₀ hL hη hStep
    have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
    have hh : 0 ≤ h := by
      by_contra! hn
      have hneg : C*L₀*h*L ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le) hL
      linarith only [hneg,hStep,hch]
    let h' := h*(ch₀/ch)
    have h'ge : h ≤ h' := le_mul_of_one_le_right hh ((le_div_iff₀ hch).2 (by simpa using hle))
    have he : C*L₀*h'*L = ch₀ := by
      calc
        _ = (C*L₀*h*L)*(ch₀/ch) := by dsimp [h']; ring
        _ = _ := by rw [hStep,mul_div_cancel₀ _ hch.ne']
    have hE := H.physicalEnergy hL₀ hL hη he
    apply le_trans _ hE
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h'ge (sq_nonneg _)) (by positivity)

/-- For any chosen native upper bound on the physical step, source and
local predictor/corrector parameters can be frozen compatibly. -/
theorem exists_shrunk_native_analytic_packet {amp ca bLog Csp C room : ℝ}
    (ha : 0 < amp) (hca : 0 < ca) (hb : 0 ≤ bLog) (hCsp : 0 < Csp)
    (hC : 1 ≤ C) (hRoom : 0 < room) :
    ∃ P : PaperSchedule (32*(16+C)) (160*(16+C)) (1/32) (32*(16+C)) amp bLog Csp,
      ∃ kt r₀ rL Cclip : ℝ,
        PaperCommonLocalMargins ca amp C P.step kt r₀ rL Cclip ∧
        P.step ≤ room ∧ P.step ≤ 1/2 ∧
          4*Cclip^2*Csp*P.step ≤ 1/128 := by
  have hf : 1 ≤ 32*(16+C) := by linarith only [hC]
  obtain ⟨P⟩ := nonempty_paperSchedule (c := 1/32) (w := 160*(16+C)) (a := amp) hf (by positivity) (by norm_num)
    (show 0 ≤ 32*(16+C) by positivity) ha hb hCsp
  obtain ⟨ρ,hρ,reserve⟩ := paper_common_local_reserve ha.le hca
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let ch₀ := min P.step (ρ/C^2)
  have hch₀ : 0 < ch₀ := lt_min P.step_pos (by positivity)
  obtain ⟨kt,r₀,rL,Cclip,M⟩ := reserve hC hch₀ (min_le_right _ _)
  let ch := min ch₀ (min room (min (1/2) (1/(512*Cclip^2*Csp))))
  have hclip := M.clip_pos
  have hch : 0 < ch := lt_min hch₀ (lt_min hRoom (lt_min (by norm_num) (by positivity)))
  have hle : ch ≤ ch₀ := min_le_left _ _
  have H := paperCommonLocalMargins_shrink M hca hC hch hle
  refine ⟨shrinkPaperSchedule P hch (hle.trans (min_le_left _ _)) hCsp.le,
    kt,r₀,rL,Cclip,H,?_,?_,?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  · have hx : ch ≤ 1/(512*Cclip^2*Csp) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hnum := (le_div_iff₀ (show 0 < 512*Cclip^2*Csp by positivity)).1 hx
    change 4*Cclip^2*Csp*ch ≤ 1/128
    nlinarith only [hnum]

end SqrtDiffusion.Algorithm.Digestion
