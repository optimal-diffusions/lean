import SqrtDiffusion.Algorithm.NovemberPaperSelectorPhysicalMargins
import SqrtDiffusion.Algorithm.NovemberPaperProbeBankAmplitude
import SqrtDiffusion.Posterior.TiltConditioningRadiusDischarge

/-! Supply the remaining selector scalars from the paper's single
confidence and two-sided precision reserves. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Posterior

theorem paper_probe_margins_at_joint_confidence
    {H D η cs ch C L₀ floor rate c : ℝ}
    (hH : 0 < H) (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcs : 0 < cs) (hch : 0 < ch) (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀)
    (hc : 0 < c) (hrate : 0 < rate) :
    let k := C*L₀
    let L := 2*c*k
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
    cs*ch ≤ 1 →
    ch/(2*k*D) ≤ H → H ≤ ch/k → k*η*H*D ≤ ch →
    cs*ch ≤ min (1/(32*R)) ((1/32)/(8*C)) →
    cs*ch ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) →
    Real.exp (-floor*k) ≤ cs*η*ch/(2*k*D) →
    2*CBank*96^2/rate^2 ≤ C →
    let u := (cs*η)*H
    let tol := (ch/(4*k))/(8*H)
    let r := Real.sqrt u*(tol/3)
    u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧
    u*k*D ≤ min (1/(32*R)) ((1/32)/(8*C)) ∧
    u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) ∧
    r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ tol/3 ∧ u*r^2*L ≤ c := by
  intro k L CBank R hUnit hLower hUpper hDim hPrec hBank hFloor hLarge
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hC hL₀
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hb : 0 < CBank := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    dsimp only [CBank]
    positivity
  have hAmp : Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ 1/96 :=
    paper_selector_bank_amp_at_confidence hrate hb.le hC hL₀ hLarge
  have hShift : L*(cs*(ch/(4*k)))^2 ≤ 576*c := by
    have hsq : (cs*ch)^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hcs.le hch.le) hUnit 2
    have hdiv : (cs*ch)^2/(8*k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [hsq,hk])
    calc
      _ = c*((cs*ch)^2/(8*k)) := by dsimp only [L]; field_simp; ring
      _ ≤ c*1 := mul_le_mul_of_nonneg_left hdiv hc.le
      _ ≤ _ := by linarith only [hc.le]
  exact paper_selector_physical_margins hH hk hD hη hη1 hcs hch hk0.le hL
    hUnit hLower hUpper hDim (by simpa only [div_self hk0.ne',mul_one] using hPrec)
    (by simpa only [div_self hk0.ne',mul_one] using hBank) hFloor hAmp hShift

end SqrtDiffusion.NovemberGridPadding.SinglePath
