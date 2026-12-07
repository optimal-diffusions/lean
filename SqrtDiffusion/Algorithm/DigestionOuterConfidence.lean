import SqrtDiffusion.Algorithm.DigestionUniformNumericScale
import SqrtDiffusion.Algorithm.DigestionUniformScoreScale
import SqrtDiffusion.Algorithm.DigestionUniformBankCalibration
import SqrtDiffusion.Algorithm.DigestionUniformScheduleSizes
import SqrtDiffusion.Algorithm.DigestionNativeClippingEnvelope

/-! Final confidence is chosen only after the fixed posterior, predictor,
cap, and step-length constants. The object carries no input dimension,
noise parameter, prior, or accuracy. -/
noncomputable section
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

structure FixedTableConstants where
  cSigma : ℝ
  CK : ℝ
  CO : ℝ
  Ca : ℝ
  Cclip : ℝ
  Csel : ℝ
  CJ : ℝ
  Cr : ℝ
  Cm : ℝ

def FixedTableConstants.install (f : FixedTableConstants) (Cstar ds ε δ η : ℝ) : Parameters where
  ds := ds
  epsilon := ε
  delta := δ
  eta := η
  Cstar := Cstar
  cSigma := f.cSigma
  CK := f.CK
  CO := f.CO
  Ca := f.Ca
  Cclip := f.Cclip
  Csel := f.Csel
  CJ := f.CJ
  Cr := f.Cr
  Cm := f.Cm

def FixedTableConstants.countReserve (f : FixedTableConstants) : ℝ :=
  2*(max (1+4/f.cSigma) (1+f.CK*(4/f.cSigma+2+10*f.CO/f.cSigma)))*
    (5+f.Csel+paperPredictorCubic f.CJ f.Cr f.Cm)

def FixedTableConstants.scoreReserve (f : FixedTableConstants) (κ : ℝ) : ℝ :=
  4096+60*(nativeBankFactor κ f.cSigma+
    nativePredictorFactor (paperPredictorCubic f.CJ f.Cr f.Cm) f.cSigma)

def FixedTableConstants.clipCoefficient (f : FixedTableConstants) : ℝ :=
  360*Real.exp 1*f.Cclip^2*f.cSigma+4

structure FixedTableConstants.AbsoluteConfidence (f : FixedTableConstants)
    (κ Cp Csp C : ℝ) : Prop where
  large : 64 ≤ C
  retained : 96*Csp^2 ≤ C
  inner : 4*Csp ≤ C
  count : f.countReserve ≤ C
  score : f.scoreReserve κ ≤ C
  logSigma : -2*Real.log f.cSigma ≤ C
  logBank : 2*Real.log (24*Real.sqrt (2*nativeBankMomentConstant)) ≤ C
  logPersistence : Real.log (60000000*(4*Cp)^2) ≤ C

theorem FixedTableConstants.choose_absolute_confidence (f : FixedTableConstants)
    (κ Cp Csp neededNumerical neededClip : ℝ) :
    ∃ C : ℝ, neededNumerical ≤ C ∧ neededClip ≤ C ∧ f.AbsoluteConfidence κ Cp Csp C := by
  let C := 64+
    max 0 (96*Csp^2)+max 0 (4*Csp)+max 0 f.countReserve+max 0 (f.scoreReserve κ)+
    max 0 (-2*Real.log f.cSigma)+max 0 (2*Real.log (24*Real.sqrt (2*nativeBankMomentConstant)))+
    max 0 (Real.log (60000000*(4*Cp)^2))+max 0 neededNumerical+max 0 neededClip
  have h₁ : 0 ≤ max 0 (96*Csp^2) := le_max_left _ _
  have h₂ : 0 ≤ max 0 (4*Csp) := le_max_left _ _
  have h₃ : 0 ≤ max 0 f.countReserve := le_max_left _ _
  have h₄ : 0 ≤ max 0 (f.scoreReserve κ) := le_max_left _ _
  have h₅ : 0 ≤ max 0 (-2*Real.log f.cSigma) := le_max_left _ _
  have h₆ : 0 ≤ max 0 (2*Real.log (24*Real.sqrt (2*nativeBankMomentConstant))) := le_max_left _ _
  have h₇ : 0 ≤ max 0 (Real.log (60000000*(4*Cp)^2)) := le_max_left _ _
  have h₈ : 0 ≤ max 0 neededNumerical := le_max_left _ _
  have h₉ : 0 ≤ max 0 neededClip := le_max_left _ _
  have hsum : ∀ {x y : ℝ}, x ≤ y → y ≤ C → x ≤ C := fun h₀ h₁ => h₀.trans h₁
  refine ⟨C,hsum (le_max_right 0 neededNumerical) ?_,hsum (le_max_right 0 neededClip) ?_,
    ⟨?_,hsum (le_max_right 0 (96*Csp^2)) ?_,hsum (le_max_right 0 (4*Csp)) ?_,
      hsum (le_max_right 0 f.countReserve) ?_,hsum (le_max_right 0 (f.scoreReserve κ)) ?_,
      hsum (le_max_right 0 (-2*Real.log f.cSigma)) ?_,
      hsum (le_max_right 0 (2*Real.log (24*Real.sqrt (2*nativeBankMomentConstant)))) ?_,
      hsum (le_max_right 0 (Real.log (60000000*(4*Cp)^2))) ?_⟩⟩ <;>
      unfold C <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]

theorem FixedTableConstants.AbsoluteConfidence.actual_margins {f : FixedTableConstants}
    {κ Cp Csp C L D : ℝ} (h : f.AbsoluteConfidence κ Cp Csp C)
    (hL : (1/2:ℝ) ≤ L) (hD : 1 ≤ D) (hDlog : Real.log D ≤ C*L)
    (hCp : 1 ≤ Cp) (hsp : 0 < Csp) :
    let ell := C*L
    2 ≤ ell/Csp ∧ -Real.log f.cSigma ≤ ell ∧
    Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-ell) ≤ 1/24 ∧
    Real.log (60000000*(4*Cp*D)^2) ≤ 4*Cp*ell := by
  intro ell
  have hC : 0 ≤ C := by linarith only [h.large]
  have hE : C/2 ≤ ell := by
    have h₁ := mul_le_mul_of_nonneg_left hL hC
    change C/2 ≤ C*L
    nlinarith only [h₁]
  have hR : 2 ≤ ell/Csp := (le_div_iff₀ hsp).2 (by linarith only [hE,h.inner])
  have hσ : -Real.log f.cSigma ≤ ell := by linarith only [hE,h.logSigma]
  let B := Real.sqrt (2*nativeBankMomentConstant)
  have hB : 0 < B := Real.sqrt_pos.2 (mul_pos (by norm_num) nativeBankMomentConstant_pos)
  have hBlog : Real.log (24*B) ≤ ell := by linarith only [hE,h.logBank]
  have hBexp := Real.exp_le_exp.mpr hBlog
  rw [Real.exp_log (by positivity)] at hBexp
  have hBT : B*Real.exp (-ell) ≤ 1/24 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith only [hBexp])
  have hNumer : Real.log (60000000*(4*Cp*D)^2) ≤ 4*Cp*ell := by
    have hCp0 : 0 < Cp := zero_lt_one.trans_le hCp
    have hD0 : 0 < D := zero_lt_one.trans_le hD
    have hLog : Real.log (60000000*(4*Cp*D)^2) =
        Real.log (60000000*(4*Cp)^2)+2*Real.log D := by
      rw [mul_pow,← mul_assoc,Real.log_mul (by positivity) (by positivity : D^2 ≠ 0),Real.log_pow]
      norm_num
    rw [hLog]
    have hUp : Real.log (60000000*(4*Cp)^2) ≤ 2*ell := by linarith only [hE,h.logPersistence]
    have hℓ0 : 0 ≤ ell := (by linarith only [hC] : 0 ≤ C/2).trans hE
    nlinarith only [hUp,hDlog,mul_le_mul_of_nonneg_right hCp hℓ0]
  exact ⟨hR,hσ,hBT,hNumer⟩

end SqrtDiffusion.Algorithm.Digestion
