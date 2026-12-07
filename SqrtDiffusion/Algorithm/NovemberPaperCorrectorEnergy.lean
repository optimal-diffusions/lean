import SqrtDiffusion.Corrector.NovemberBoundedTiltLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The clipping energy meets the actual bounded-loss threshold at
exponentially small local tolerance, using only a quadratic step reserve. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Corrector.November

theorem paper_corrector_clip_energy_at_reserve
    {C L₀ L η h ch clip clip₀ ρ rate : ℝ}
    (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀) (hL : 0 ≤ L) (hη : 0 < η)
    (hch : 0 < ch) (hclip : 0 ≤ clip) (hρ : 0 < ρ)
    (hrate : 0 ≤ rate) (hClip : clip ≤ clip₀*C)
    (hStep : C*L₀*h*L = ch) (hReserve : ch ≤ ρ/C^2)
    (hSmall : clip₀^2*ρ*(1+2*Real.log 1000+2*rate) ≤ 2) :
    let ε := Real.exp (-(rate*(C*L₀)))
    let R := clip*Real.sqrt (η*L)
    h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000) := by
  intro ε R
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hL₀p : 0 < L₀ := zero_lt_one.trans_le hL₀
  have hP0 : 0 < C*L₀ := mul_pos hCp hL₀p
  have hP : 1 ≤ C*L₀ := one_le_mul_of_one_le_of_one_le hC hL₀
  have hpε : 0 < ε := Real.exp_pos _
  have hlog : Real.log (1/(ε/1000)) = Real.log 1000+rate*(C*L₀) := by
    have he : 1/(ε/1000) = 1000/ε := by rw [one_div_div]
    rw [he,Real.log_div (by norm_num : (1000:ℝ) ≠ 0) hpε.ne']
    dsimp only [ε]
    rw [Real.log_exp,sub_neg_eq_add]
  let V := 1+2*Real.log 1000
  have hV : 0 < V := by
    have h0 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
    dsimp [V]
    linarith only [h0]
  have hDen : 1+2*Real.log (1/(ε/1000)) = V+2*rate*(C*L₀) := by
    rw [hlog]
    unfold V
    ring
  have hDen0 : 0 < V+2*rate*(C*L₀) := by positivity
  have hDenBound : V+2*rate*(C*L₀) ≤ (V+2*rate)*(C*L₀) := by
    nlinarith only [mul_le_mul_of_nonneg_left hP hV.le]
  have hSmallMul : clip^2*ch ≤ clip₀^2*ρ := by
    have hs := (le_div_iff₀ (sq_pos_of_pos hCp)).mp hReserve
    have hR2 := pow_le_pow_left₀ hclip hClip 2
    calc
      _ ≤ (clip₀*C)^2*ch := mul_le_mul_of_nonneg_right hR2 hch.le
      _ = clip₀^2*(ch*C^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have hSL : h*L = ch/(C*L₀) :=
    (eq_div_iff hP0.ne').mpr (by nlinarith only [hStep])
  have hEnergy : h*R^2/(2*η) = (clip^2*ch/2)/(C*L₀) := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hη.le hL)]
    calc
      _ = clip^2*(h*L)/2 := by field_simp
      _ = _ := by rw [hSL]; ring
  rw [hEnergy,boundedLossEnergyThreshold,hDen,← one_div]
  apply (div_le_div_iff₀ hP0 hDen0).mpr
  calc
    _ ≤ (clip₀^2*ρ/2)*((V+2*rate)*(C*L₀)) :=
      mul_le_mul (by linarith only [hSmallMul]) hDenBound hDen0.le (by positivity)
    _ = (clip₀^2*ρ*(V+2*rate)/2)*(C*L₀) := by ring
    _ ≤ 1*(C*L₀) := by
      apply mul_le_mul_of_nonneg_right _ hP0.le
      dsimp only [V]
      linarith only [hSmall]

end SqrtDiffusion.NovemberGridPadding.SinglePath
