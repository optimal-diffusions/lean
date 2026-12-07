import SqrtDiffusion.Algorithm.DigestionRightTerminalRates

/-! A single scalar comparison closes all source charges without paying the
total timeout failure a second time in the Hellinger triangle. -/

noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

theorem terminal_ledger_numeric {ε εsc η ℓ T visits localNum scoreCoeff
    badMass capMass numerical exceptional scoreGain capScore : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hbad : badMass ≤ numerical+scoreGain*εsc^2)
    (hcap : capMass ≤ ε^4/16+exceptional+capScore*εsc^2)
    (hnum : 8*visits*localNum+16*numerical+4*exceptional ≤ ε^2/4)
    (hscore : 8*scoreCoeff*T+16*scoreGain+4*capScore ≤ ℓ^6/η) :
    2*(ε^2/4+4*(visits*localNum+2*badMass+scoreCoeff*(T*εsc^2)))+4*capMass ≤
      ε^2+(εsc/Real.sqrt η*ℓ^3)^2 := by
  have hεsq : ε^2 ≤ 1 := by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hε1),hε1]
  have hε4 : ε^4 ≤ ε^2 := by nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hεsq)]
  have hcoef := mul_le_mul_of_nonneg_right hscore (sq_nonneg εsc)
  have hs : (εsc/Real.sqrt η*ℓ^3)^2 = (ℓ^6/η)*εsc^2 := by
    have hh : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
    rw [mul_pow,div_pow,Real.sq_sqrt hη.le]
    ring
  rw [hs]
  linarith only [hbad,hcap,hnum,hcoef,hε4]

theorem terminal_scoreCoefficient_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    4*(1+η)^2/η ≤ 16/η := by
  apply div_le_div_of_nonneg_right _ hη.le
  nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+η by positivity)
    (show 1+η ≤ 2 by linarith only [hη1]) 2]

end SqrtDiffusion.Algorithm.Digestion
