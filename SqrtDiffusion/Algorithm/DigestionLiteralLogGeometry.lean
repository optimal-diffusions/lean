import SqrtDiffusion.Algorithm.DigestionLiteralGridGeometry
import SqrtDiffusion.Algorithm.DigestionQueryWork
import SqrtDiffusion.Algorithm.DigestionLiteralLogFacts

/-! The actual confidence logarithm, exact horizon, and two-regime count,
uniform in the ambient dimension and without a dimension--eta relation. -/
noncomputable section
open Real SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.rawBudget_le_literal_rate (p : Parameters) {d : ℕ}
    (hd : 1 ≤ d) (hds : 1 ≤ p.ds) (hdsd : p.ds ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/2)
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm) (hCs : 0 ≤ p.Csel)
    (hCK : 0 ≤ p.CK) (hCO : 0 ≤ p.CO)
    (hC : 64 ≤ p.Cstar)
    (hReserve : 2*(max (1+4/p.cSigma) (1+p.CK*(4/p.cSigma+2+10*p.CO/p.cSigma)))*
      (5+p.Csel+paperPredictorCubic p.CJ p.Cr p.Cm) ≤ p.Cstar) :
    (p.rawBudget d:ℝ) ≤ (Real.sqrt p.ds+p.eta*p.ds)*(p.ell d)^6 := by
  obtain ⟨hL,hAccuracy,hExp,hT0,hTL,hηL,hηU,hSmall⟩ :=
    p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  let L₀ := p.baseLog d
  let L := max 1 L₀
  let c := p.config d
  let T := c.b-c.a
  let C := p.Cstar
  change 64 ≤ C at hC
  let e := p.ell d
  let ν := max (Real.sqrt c.D) (c.eta*c.D)
  let hc := c.hc (p.gridCount d) (p.scaleCount d)
  let CV := max (1+4/p.cSigma) (1+p.CK*(4/p.cSigma+2+10*p.CO/p.cSigma))
  let CR := 5+p.Csel+paperPredictorCubic p.CJ p.Cr p.Cm
  have he : e = C*L₀ := rfl
  have hL₀0 : 0 ≤ L₀ := by linarith only [hL]
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLL : L ≤ 2*L₀ := max_le (by linarith only [hL]) (by linarith only [hL])
  have hLe : L ≤ e := hLL.trans (by
    rw [he]
    exact mul_le_mul_of_nonneg_right (show 2 ≤ C by linarith only [hC]) hL₀0)
  have he1 := hL1.trans hLe
  have hTlow : (1/2:ℝ) ≤ T := (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans hT0
  have hTpos : 0 < T := by linarith only [hTlow]
  have hD : 1 ≤ c.D := hds.trans (le_add_of_nonneg_right (show 0 ≤ e from zero_le_one.trans he1))
  have hs : 0 < c.sigma := div_pos hσ (zero_lt_one.trans_le he1)
  have hσle : c.sigma ≤ 1/2 :=
    (div_le_self hσ.le he1).trans hσ1
  have hStart : c.sigma ≤ T*c.D := hσle.trans (hTlow.trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hD hTpos.le]))
  obtain ⟨hN,hhf,hfLo,hfHi,hfine,hcoarseLo,hcoarseHi,hInv,hJLog⟩ :=
    p.nativeGridGeometry d (sub_pos.mp hTpos) hD hs hη hη1 hStart
  have hh : 0 < hc := hhf.trans_le hfine
  have hInv' : hc⁻¹ ≤ (2/p.cSigma)*e*ν := hInv.trans_eq (by
    change 2*ν/(p.cSigma/e)=_
    rw [div_div_eq_mul_div]
    ring)
  have hCD : c.D ≤ (1+C)*Real.exp L₀ := by
    have hLexp : L₀ ≤ Real.exp L₀ := by linarith only [Real.add_one_le_exp L₀]
    have hEL := mul_le_mul_of_nonneg_left hLexp (show 0 ≤ C by linarith only [hC])
    change p.ds+e ≤ _
    rw [he]
    nlinarith only [hdsd,hExp,hEL]
  have hCL : Real.log (1+C) ≤ C/4 := by
    have hp := Real.pow_div_factorial_le_exp (C/4) (by linarith only [hC]) 2
    norm_num at hp
    apply (Real.log_le_iff_le_exp (by linarith only [hC])).2
    have hAux := mul_nonneg (show 0 ≤ C-64 by linarith only [hC])
      (show 0 ≤ C by linarith only [hC])
    have hp' : 1+C ≤ (C/4)^2/2 := by nlinarith only [hC,hAux]
    exact hp'.trans hp
  have hlogD : Real.log c.D ≤ e := by
    have h := Real.log_le_log (zero_lt_one.trans_le hD) hCD
    rw [Real.log_mul (by linarith only [hC]) (Real.exp_pos _).ne',Real.log_exp] at h
    have h' : L₀+C/4 ≤ e := by
      rw [he]
      have hhalf₁ : L₀ ≤ (C*L₀)/2 := by
        linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ C by linarith only [hC]) hL₀0]
      have hhalf₂ : C/4 ≤ (C*L₀)/2 := by
        linarith only [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ L₀ from hL)
          (show 0 ≤ C by linarith only [hC])]
      linarith only [hhalf₁,hhalf₂]
    linarith only [h,hCL,h']
  have hJ : (p.scaleCount d:ℝ) ≤ 2*e := by
    have hLog : Real.log 2 > 0 := Real.log_pos (by norm_num)
    have hLogHalf : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hB : Real.logb 2 (2*Real.sqrt c.D) ≤ 2*e := by
      unfold Real.logb
      apply (div_le_iff₀ hLog).2
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hD)).ne',
        Real.log_sqrt (zero_le_one.trans hD)]
      have hB' := mul_le_mul_of_nonneg_right hLogHalf (show 0 ≤ e by linarith only [he1])
      have he' := mul_le_mul_of_nonneg_left he1 hLog.le
      nlinarith only [hB',he',hlogD]
    exact hJLog.trans hB
  have hSh (hn : ¬(1 ≤ T ∧ 8*T^2 ≤ p.ds)) : p.ds ≤ 8*e^2 := by
    by_cases ht : 1 ≤ T
    · have hx : p.ds < 8*T^2 := lt_of_not_ge (fun h => hn ⟨ht,h⟩)
      have hTe : T ≤ e := hTL.trans ((le_max_right _ _).trans hLe)
      exact hx.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTpos.le hTe 2) (by norm_num))
    · have hdTwo := hSmall (lt_of_not_ge ht)
      have hle : (d:ℝ) ≤ 2 := by exact_mod_cast hdTwo
      exact (hdsd.trans hle).trans (by nlinarith only [one_le_pow₀ (n:=2) he1])
  have h := p.rawBudget_work_of_visit_geometry d hCJ hCr hCm hCs hL1 hLe hηL
    (hηU.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    hds hη.le hσ hCK hCO hTpos.le (hTL.trans ((le_max_right _ _).trans hLe)) hh hInv' hJ hSh
  have hCV0 : 0 ≤ CV := (by positivity : 0 ≤ 1+4/p.cSigma).trans (le_max_left _ _)
  have hCR0 : 0 ≤ CR := by
    unfold CR paperPredictorCubic
    positivity
  calc
    _ ≤ CV*CR*e^5*L*(Real.sqrt p.ds+p.eta*p.ds) := h
    _ ≤ CV*CR*e^5*(2*L₀)*(Real.sqrt p.ds+p.eta*p.ds) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL (by positivity)) (by positivity)
    _ = (2*CV*CR)*(e^5*L₀*(Real.sqrt p.ds+p.eta*p.ds)) := by ring
    _ ≤ C*(e^5*L₀*(Real.sqrt p.ds+p.eta*p.ds)) :=
      mul_le_mul_of_nonneg_right hReserve (by positivity)
    _ = _ := by rw [show C*(e^5*L₀*(Real.sqrt p.ds+p.eta*p.ds)) =
      (C*L₀)*e^5*(Real.sqrt p.ds+p.eta*p.ds) by ring,← he]; ring

end SqrtDiffusion.Algorithm.Digestion
