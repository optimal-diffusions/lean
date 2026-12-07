import SqrtDiffusion.Algorithm.NovemberPaperCorrectorEnergy
import SqrtDiffusion.Posterior.ForwardMoments

/-! One linear clipping radius coefficient and one quadratic step
reserve satisfy the numerical corrector gates on both dissipation cases. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Posterior SqrtDiffusion.Corrector.November

def generalClipLower (c a f : ℝ) : ℝ :=
  16*((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp c/6)))*
    ((3*f+1)*Real.sqrt (2*Real.exp 2))+4*Real.exp 1*(3*f+a+1/256)+(3*f+1))

def unitClipLower (c f : ℝ) : ℝ :=
  16*((2*Real.exp 1)*(32*(1+1/c))*((f+1)*Real.sqrt (2*Real.exp 2))+
    4*Real.exp 1*(3*f+1/256))

theorem paper_corrector_uniform_reserve {a F c rL₀ rate : ℝ}
    (ha : 0 ≤ a) (hF : 1 ≤ F) (hc : 0 < c) (hRate : 0 ≤ rate) :
    ∃ B ρ : ℝ, 0 < B ∧ 0 < ρ ∧
      ∀ {C f ch : ℝ}, 1 ≤ C → 1 ≤ f → f ≤ C*F → 0 < ch → ch ≤ ρ/C^2 →
        let Cclip := B*C
        generalClipLower c a f ≤ Cclip ∧ unitClipLower c f ≤ Cclip ∧
        4*Real.exp 2*(rL₀*C)^2*ch ≤ 1/4 ∧
        (∀ {L₀ h L η : ℝ}, 1 ≤ L₀ → 0 ≤ L → 0 < η → C*L₀*h*L = ch →
          h*(Cclip*Real.sqrt (η*L))^2/(2*η) ≤
            boundedLossEnergyThreshold (Real.exp (-(rate*(C*L₀)))/1000)) := by
  have hu : 0 < forwardMomentsExp c := forwardMomentsExp_pos hc
  have hF₀ := zero_lt_one.trans_le hF
  let B := 1+generalClipLower c a F+unitClipLower c F
  have hG₀ : 0 ≤ generalClipLower c a F := by unfold generalClipLower; positivity
  have hU₀ : 0 ≤ unitClipLower c F := by unfold unitClipLower; positivity
  have hB : 0 < B := by dsimp only [B]; linarith only [hG₀,hU₀]
  let S := 1+2*Real.log 1000+2*rate
  have hS : 0 < S := by
    dsimp only [S]
    linarith only [Real.log_nonneg (show (1:ℝ)≤1000 by norm_num),hRate]
  let ρ := min ((1/4)/(4*Real.exp 2*(rL₀^2+1))) (2/(B^2*S))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₁ : ρ ≤ (1/4)/(4*Real.exp 2*(rL₀^2+1)) := min_le_left _ _
  have hρ₂ : ρ ≤ 2/(B^2*S) := min_le_right _ _
  have hClipRes₀ := (le_div_iff₀ (show 0 < B^2*S by positivity)).mp hρ₂
  have hClipRes : B^2*ρ*S ≤ 2 := by nlinarith only [hClipRes₀]
  refine ⟨B,ρ,hB,hρ,?_⟩
  intro C f ch hC hf hfC hch hStepBound Cclip
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hf0 : 0 ≤ f := zero_le_one.trans hf
  let G := ((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp c/6))))*Real.sqrt (2*Real.exp 2)
  let U := ((2*Real.exp 1)*(32*(1+1/c)))*Real.sqrt (2*Real.exp 2)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hExp := Real.exp_nonneg 1
  have h1 : 3*f+1 ≤ C*(3*F+1) := by nlinarith only [hfC,hC]
  have h2 : 3*f+a+1/256 ≤ C*(3*F+a+1/256) := by
    nlinarith only [hfC,mul_le_mul_of_nonneg_right hC (show 0 ≤ a+1/256 by positivity)]
  have h3 : f+1 ≤ C*(F+1) := by nlinarith only [hfC,hC]
  have h4 : 3*f+1/256 ≤ C*(3*F+1/256) := by nlinarith only [hfC,hC]
  have hGen : generalClipLower c a f ≤ C*generalClipLower c a F := by
    have hg := mul_le_mul_of_nonneg_left h1 hG
    have he := mul_le_mul_of_nonneg_left h2 hExp
    unfold generalClipLower
    unfold G at hg
    nlinarith only [hg,he,h1]
  have hUnit : unitClipLower c f ≤ C*unitClipLower c F := by
    have hg := mul_le_mul_of_nonneg_left h3 hU
    have he := mul_le_mul_of_nonneg_left h4 hExp
    unfold unitClipLower
    unfold U at hg
    nlinarith only [hg,he]
  have hbG : generalClipLower c a F ≤ B := by dsimp only [B]; linarith only [hU₀]
  have hbU : unitClipLower c F ≤ B := by dsimp only [B]; linarith only [hG₀]
  have hStep := (le_div_iff₀ (sq_pos_of_pos hC0)).mp hStepBound
  have hTilt : 4*Real.exp 2*(rL₀*C)^2*ch ≤ 1/4 := by
    have hr := (le_div_iff₀ (show 0<4*Real.exp 2*(rL₀^2+1) by positivity)).mp hρ₁
    have hm := mul_le_mul_of_nonneg_left hStep (show 0≤4*Real.exp 2*rL₀^2 by positivity)
    nlinarith only [hr,hm,mul_nonneg (Real.exp_nonneg 2) hρ.le]
  refine ⟨hGen.trans (by simpa only [Cclip,mul_comm] using mul_le_mul_of_nonneg_left hbG hC0.le),
    hUnit.trans (by simpa only [Cclip,mul_comm] using mul_le_mul_of_nonneg_left hbU hC0.le),
    hTilt,?_⟩
  intro L₀ h L η hL₀ hL hη hStepEq
  exact paper_corrector_clip_energy_at_reserve hC hL₀ hL hη hch
    (mul_nonneg hB.le hC0.le) hρ hRate le_rfl hStepEq hStepBound hClipRes

end SqrtDiffusion.NovemberGridPadding.SinglePath
