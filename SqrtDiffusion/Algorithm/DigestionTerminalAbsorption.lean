import SqrtDiffusion.Algorithm.DigestionTerminalScalar
import SqrtDiffusion.Algorithm.NovemberPaperConfidenceLedger

/-! Dimension-independent final constants. Envelopes use the actual plain
logarithm, not a changed algorithmic confidence parameter at small d. -/
noncomputable section
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

theorem terminal_drift_absorbs {L C T J η scoreCoeff scoreGain capScore A B : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hL : (1/2:ℝ) ≤ L)
    (hC : 1 ≤ C) (ht : 0 ≤ T) (htL : T ≤ L)
    (hJ : J ≤ B*C*L)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRow : scoreCoeff ≤ 4*(1+η)^2/η)
    (hHist : 16*scoreGain+4*capScore ≤ A*(C*L)^4*J*T/η)
    (hFinal : 4096+A*B ≤ C) :
    8*scoreCoeff*T+16*scoreGain+4*capScore ≤ (C*L)^6/η := by
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hL5 : 1 ≤ 32*L^5 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 5
    nlinarith only [hp]
  have hTL : T ≤ 32*L^6 := htL.trans (by nlinarith only [mul_le_mul_of_nonneg_right hL5 hL0])
  have hC5 : 1 ≤ C^5 := one_le_pow₀ hC
  have hR : 8*scoreCoeff*T ≤ (4096*C^5*L^6)/η := by
    calc
      _ ≤ (8*(16/η))*T := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRow.trans (terminal_scoreCoefficient_le hη hη1)) (by norm_num)) ht
      _ = (128*T)/η := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by nlinarith only [hTL, mul_le_mul_of_nonneg_right hC5 (pow_nonneg hL0 6)]) hη.le
  have hH : 16*scoreGain+4*capScore ≤ A*B*C^5*L^6/η := by
    refine hHist.trans (div_le_div_of_nonneg_right ?_ hη.le)
    have hJT : J*T ≤ (B*C*L)*L := mul_le_mul hJ htL ht (by positivity)
    calc
      _ = A*(C*L)^4*(J*T) := by ring
      _ ≤ A*(C*L)^4*((B*C*L)*L) := mul_le_mul_of_nonneg_left hJT (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (4096*C^5*L^6)/η+(A*B*C^5*L^6)/η := by linarith only [hR,hH]
    _ = ((4096+A*B)*(C^5*L^6))/η := by ring
    _ ≤ (C*(C^5*L^6))/η := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFinal (by positivity)) hη.le
    _ = _ := by ring

/-- Exponential headroom at the actual logarithm even if the minimal
input logarithm is below one, with no relationship of dimension to η. -/
theorem terminal_numerical_absorbs {a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (p q : ℕ) :
    ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ {C L ε : ℝ}, C₀ ≤ C → (1/2:ℝ) ≤ L →
      0 < ε → -Real.log (ε/2) ≤ L →
      A*L^p*C^q*Real.exp ((B-a*C)*L) ≤ ε^2/4 := by
  obtain ⟨C₁,hC₁,H⟩ := paper_confidence_absorbs_polynomial
    (a:=a) (A:=A*(2:ℝ)^q) (B:=B/2) ha (by positivity) p q
  refine ⟨2*C₁,by linarith only [hC₁],?_⟩
  intro C L ε hC hL hε hlog
  have hC0 : 0 ≤ C/2 := by linarith only [hC,hC₁]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hHalf : 0 < ε/2 := by positivity
  have hSource := H (C:=C/2) (L:=2*L) (ξ:=ε/2) (by linarith only [hC]) (by linarith only [hL])
    hHalf (by linarith only [hlog,hL])
  have hEq : (B/2-a*(C/2))*(2*L) = (B-a*C)*L := by ring
  rw [hEq] at hSource
  calc
    _ = (A*L^p*((2:ℝ)^q*(C/2)^q))*Real.exp ((B-a*C)*L) := by
      rw [← mul_pow]
      ring
    _ = A*L^p*(C/2)^q*(2:ℝ)^q*Real.exp ((B-a*C)*L) := by ring
    _ ≤ A*(2:ℝ)^q*(2*L)^p*(C/2)^q*Real.exp ((B-a*C)*L) := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0
        (show L ≤ 2*L by linarith only [hL]) p)
        (show 0 ≤ A*(2:ℝ)^q*(C/2)^q*Real.exp ((B-a*C)*L) by positivity)
      convert h using 1 <;> ring
    _ ≤ (ε/2)^2 := hSource
    _ = _ := by ring

end SqrtDiffusion.Algorithm.Digestion
