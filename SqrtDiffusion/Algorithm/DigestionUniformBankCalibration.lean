import SqrtDiffusion.Algorithm.DigestionFixedBankUniformGeometry
import SqrtDiffusion.Algorithm.DigestionPureSchedule

/-! Fixed bank calibration at the actual per-site dyadic capacity. The
analysis envelope is 4D, but the paid precision remains sigma/(ell D). -/
noncomputable section
open Set SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

def nativeBankMomentConstant : ℝ := (Real.log 5+1)/(Real.log 2/4)

def nativeBankRadiusCoefficient (κ : ℝ) : ℝ :=
  conditioningRadiusCoefficient (1/32) κ 2*(1+4)*(1+1)

theorem nativeBankMomentConstant_pos : 0 < nativeBankMomentConstant := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₅ := Real.log_pos (by norm_num : (1:ℝ) < 5)
  unfold nativeBankMomentConstant
  positivity

theorem Parameters.uniform_native_bank_margins (p : Parameters) {d : ℕ}
    (g : p.GridSetup d) (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1)
    {κ c : ℝ} (hc : 0 < c)
    (hlog : Real.log (p.config d).D ≤ p.ell d) (hlogσ : -Real.log p.cSigma ≤ p.ell d)
    (hBankTail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24)
    (hSmallA : 4*p.cSigma ≤ min (1/(32*nativeBankRadiusCoefficient κ)) ((1/32:ℝ)/8))
    (hSmallB : 4*p.cSigma ≤ (1/8:ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient κ))
    (s : Site (p.gridCount d)) (hs : s.val < p.gridCount d) :
    let cfg := p.config d
    let hf := cfg.hf (p.gridCount d)
    let H := step hf (capacity (p.scaleCount d) s.val hs)
    let a := cfg.precision
    let TOL := cfg.sigma/(8*H)
    let r := Real.sqrt a*(TOL/3)
    let clock := uniformClock cfg.a cfg.b s
    let D' := 4*cfg.D
    let k := p.ell d
    0 < a ∧ p.eta*H*cfg.D ≤ cfg.sigma ∧
    clock+Real.log (Oracle.queryScale a) ∈ Icc cfg.a cfg.b ∧
    (a ≤ 1 ∧ Real.exp (-4*k) ≤ a ∧
    a*k*D' ≤ min (1/(32*nativeBankRadiusCoefficient κ)) ((1/32:ℝ)/8) ∧
    a*k*D' ≤ (1/8:ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient κ) ∧
    r^2 ≤ D' ∧ Real.exp (-2*k)*Real.sqrt (2*k*nativeBankMomentConstant) ≤ TOL/3 ∧
    a*r^2*(2*c*k) ≤ c) := by
  intro cfg hf H a TOL r clock D' k
  let ν := max (Real.sqrt cfg.D) (p.eta*cfg.D)
  have hN := g.count
  have hE := g.confidence
  have hD := g.dimension
  have hD0 : 0 < cfg.D := zero_lt_one.trans_le hD
  have hν : 0 < ν := (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
  have hhf := g.fine_pos
  have hHa : 0 < H := step_pos hhf _
  have hmin : cfg.sigma/(2*cfg.D) ≤ H := by
    have h := step_le_of_le hhf.le (Nat.zero_le (capacity (p.scaleCount d) s.val hs))
    rw [step_zero] at h
    exact g.fine_lower.trans h
  have hU : H ≤ cfg.sigma/ν :=
    (step_le_of_le hhf.le (capacity_mem hs).1).trans g.coarse_upper
  have hMax := (le_div_iff₀ hν).1 hU
  have hHη : p.eta*H*cfg.D ≤ cfg.sigma := by
    have h := (mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt cfg.D) (p.eta*cfg.D)) hHa.le).trans hMax
    nlinarith only [h]
  have hU' : H ≤ cfg.sigma/Real.sqrt cfg.D := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hD0)).2
    exact (mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt cfg.D) (p.eta*cfg.D)) hHa.le).trans hMax
  have hS : cfg.sigma ≤ p.cSigma := div_le_self hσ.le hE
  have hS₁ : cfg.sigma ≤ 1 := hS.trans hσ1
  have ha : 0 < a := by
    change 0 < cfg.sigma/(k*cfg.D)
    exact div_pos g.step (mul_pos (zero_lt_one.trans_le hE) hD0)
  have hPrec := fixedBank_padded_upper_geometry g.step hS₁ hE hD
    (show cfg.D ≤ D' by change cfg.D ≤ 4*cfg.D; linarith only [hD]) (show D' ≤ 4*cfg.D from le_rfl)
    hHa hmin hU' hc
  obtain ⟨haU,htol,hrD,hProd,hShift⟩ := hPrec
  have hBase : cfg.sigma = p.cSigma/k := rfl
  obtain ⟨hFloor,hExp⟩ := fixedBank_lower_and_bias (b:=1) hBase hσ hE hD0
    (by simpa only [one_mul] using hlog) hlogσ nativeBankMomentConstant_pos.le hBankTail
  have hFloor' : Real.exp (-4*k) ≤ a := by
    change Real.exp (-4*k) ≤ selectorPrecision cfg.sigma k cfg.D
    simpa only [show (1:ℝ)+3=4 by norm_num] using hFloor
  have hsmall : a*k*D' ≤ 4*p.cSigma :=
    hProd.trans (mul_le_mul_of_nonneg_left hS (by norm_num))
  have hExp' : Real.exp (-2*k)*Real.sqrt (2*k*nativeBankMomentConstant) ≤ TOL/3 :=
    hExp.trans (by change (1/8:ℝ) ≤ TOL at htol; linarith only [htol])
  have hLo : 0 ≤ Real.log (Oracle.queryScale a) := by
    apply Real.log_nonneg
    unfold Oracle.queryScale
    rw [Real.one_le_sqrt]
    linarith only [ha]
  have hFineEnd : clock+hf ≤ cfg.b := by
    have ha0 : admissible s (0:Level (p.scaleCount d)) := ⟨one_dvd _, Nat.succ_le_of_lt hs⟩
    have h := physicalTime_nextSite_of_admissible cfg.a hf s (0:Level (p.scaleCount d)) ha0
    change uniformClock cfg.a cfg.b (nextSite s (0:Level (p.scaleCount d))) =
      clock+step hf (0:ℕ) at h
    rw [step_zero] at h
    rw [← h]
    exact (uniformClock_mem hN g.time.le _).2
  have hClock := uniformClock_mem hN g.time.le s
  have hQUp : Real.log (Oracle.queryScale a) ≤ hf := g.selector
  have hTime : clock+Real.log (Oracle.queryScale a) ∈ Icc cfg.a cfg.b := by
    refine ⟨?_,?_⟩
    · linarith only [hClock.1,hLo]
    · linarith only [hQUp,hFineEnd]
  exact ⟨ha,hHη,hTime,haU,hFloor',hsmall.trans hSmallA,hsmall.trans hSmallB,hrD,hExp',hShift⟩

end SqrtDiffusion.Algorithm.Digestion
