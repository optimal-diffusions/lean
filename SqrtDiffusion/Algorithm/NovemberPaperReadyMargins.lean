import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Feed the sharp good-tape position and velocity errors into the exact
row residual receiver, whose margin is on the normalized physical step. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_ready_margins_of_good_tape
    {h η L L₁ D ch a f rL : ℝ} (hh : 0 < h) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hL : 1 ≤ L) (hL₁ : 2 ≤ L₁) (hD : 1 ≤ D) (hLD : L ≤ 2*D)
    (hA : 0 ≤ a) (hF : 1 ≤ f) (hch₁ : ch ≤ 1/2)
    (hStep : L₁*h*L = ch) (hDim : L₁*η*h*D ≤ ch)
    (hRadius : 2*(3*f+a+1/256) ≤ rL)
    (hTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4) :
    let ε := Real.sqrt (η*L)
    let R := rL*Real.sqrt D
    let B := 3*f+a+1/256
    let p := 2+L₁
    3*(f*L)*(h*ε)+a*Real.sqrt L+ε/256 ≤ min R (B*Real.sqrt L) ∧
    3*(f*L)*(h*ε)+ε ≤ (3*f+1)*ε ∧
    p*h*L ≤ 1 ∧
    (2*Real.exp 2)*η*h*p*R^2 ≤ 1/4 := by
  let ε := Real.sqrt (η*L)
  let R := rL*Real.sqrt D
  let B := 3*f+a+1/256
  let p := 2+L₁
  change 3*(f*L)*(h*ε)+a*Real.sqrt L+ε/256 ≤ min R (B*Real.sqrt L) ∧
    3*(f*L)*(h*ε)+ε ≤ (3*f+1)*ε ∧ p*h*L ≤ 1 ∧
    (2*Real.exp 2)*η*h*p*R^2 ≤ 1/4
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hf0 : 0 ≤ f := by linarith only [hF]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heL : ε ≤ Real.sqrt L := by
    apply Real.sqrt_le_sqrt
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hη₁ hL0
  have hhL : h*L ≤ 1 := by
    have hhA := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ L₁ by linarith only [hL₁]) (mul_nonneg hh.le hL0)
    nlinarith only [hhA,hStep,hch₁]
  have h3 : 3*(f*L)*(h*ε) ≤ (3*f)*ε := by
    calc
      _ = (3*f*ε)*(h*L) := by ring
      _ ≤ (3*f*ε)*1 := mul_le_mul_of_nonneg_left hhL (by positivity)
      _ = _ := mul_one _
  have ha : 3*(f*L)*(h*ε)+a*Real.sqrt L+ε/256 ≤ B*Real.sqrt L := by
    dsimp [B]
    nlinarith only [h3,mul_le_mul_of_nonneg_left heL (show 0 ≤ 3*f by positivity),heL]
  have hroot : Real.sqrt L ≤ 2*Real.sqrt D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hL0,mul_pow,Real.sq_sqrt hD0]
    norm_num
    linarith only [hLD,hD]
  have hb : B*Real.sqrt L ≤ R := by
    calc
      _ ≤ B*(2*Real.sqrt D) := mul_le_mul_of_nonneg_left hroot hB
      _ = (2*B)*Real.sqrt D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRadius (Real.sqrt_nonneg _)
  refine ⟨le_min (ha.trans hb) ha,?_,?_,?_⟩
  · nlinarith only [h3]
  · have hpL : p ≤ 2*L₁ := by dsimp [p]; linarith only [hL₁]
    have H := mul_le_mul_of_nonneg_right hpL (mul_nonneg hh.le hL0)
    nlinarith only [H,hStep,hch₁]
  · have hpp : p ≤ 2*L₁ := by dsimp [p]; linarith only [hL₁]
    have hD' : η*h*p*D ≤ 2*ch := by
      have H := mul_le_mul_of_nonneg_right hpp (show 0 ≤ η*h*D by positivity)
      nlinarith only [H,hDim]
    have hR : R^2 = rL^2*D := by dsimp [R]; rw [mul_pow,Real.sq_sqrt hD0]
    rw [hR]
    calc
      _ = (2*Real.exp 2*rL^2)*(η*h*p*D) := by ring
      _ ≤ (2*Real.exp 2*rL^2)*(2*ch) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = 4*Real.exp 2*rL^2*ch := by ring
      _ ≤ _ := hTilt

end SqrtDiffusion.NovemberGridPadding.SinglePath
