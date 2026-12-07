import SqrtDiffusion.Algorithm.DigestionPureSchedule
import SqrtDiffusion.Algorithm.DigestionCorrectorBudget
import SqrtDiffusion.Algorithm.DigestionTerminalAbsorption

/-! Uniform E.3 moment conditions at each literal dyadic level and a
single exponentially small per-row numerical contribution. -/
noncomputable section
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.native_clipping_scalar (p : Parameters) (d : ℕ)
    (g : p.GridSetup d) (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/4)
    (hℓ : 2 ≤ p.ell d)
    {K CK c Crad : ℝ} (hc : 0 < c) (hCrad : 0 ≤ Crad)
    (hK : K ≤ CK*(p.config d).D)
    (hCut : 8*CK/c ≤ Crad^2)
    (hTiny : (2*Real.exp 2)*Crad^2*p.cSigma ≤ 1/4)
    (j : Level (p.scaleCount d)) :
    let cfg := p.config d
    let h := cfg.stepAt (p.gridCount d) j
    let L := 4*cfg.sigma/h
    let R := Crad*Real.sqrt cfg.D
    0 < h ∧ h ≤ 1 ∧ 1 ≤ L ∧ L ≤ 8*cfg.D ∧ 0 ≤ R ∧
      p.ell d*h*L ≤ 1 ∧ 8*K/c ≤ R^2 ∧
      (2*Real.exp 2)*p.eta*h*p.ell d*R^2 ≤ 1/4 := by
  intro cfg h L R
  let D := cfg.D
  let ν := max (Real.sqrt D) (p.eta*D)
  let t := p.ell d
  have hν1 : 1 ≤ ν := (Real.one_le_sqrt.2 g.dimension).trans (le_max_left _ _)
  have hν : 0 < ν := zero_lt_one.trans_le hν1
  have hD : 0 ≤ D := zero_le_one.trans g.dimension
  have ht : 0 < t := by change 2 ≤ t at hℓ; linarith only [hℓ]
  have hh : 0 < h := cfg.stepAt_pos g.time g.count j
  have hhL : cfg.hf (p.gridCount d) ≤ h := by
    change (p.config d).hf (p.gridCount d) ≤ (p.config d).stepAt (p.gridCount d) j
    simpa [ProgramConfig.stepAt,step,cells] using
      step_le_of_le g.fine_pos.le (show (0:ℕ) ≤ j.val from Nat.zero_le _)
  have hhU : h ≤ cfg.sigma/ν :=
    (step_le_of_le g.fine_pos.le (Nat.le_of_lt_succ j.isLt)).trans g.coarse_upper
  have hSig : cfg.sigma*t = p.cSigma := div_mul_cancel₀ _ ht.ne'
  have hhσ : h ≤ cfg.sigma := hhU.trans (div_le_self g.step.le hν1)
  have hσU : cfg.sigma ≤ 1/4 := (div_le_self hσ.le g.confidence).trans hσ1
  have hLlo : 1 ≤ L := by
    change 1 ≤ 4*cfg.sigma/h
    apply (le_div_iff₀ hh).2
    linarith only [hhσ,g.step]
  have hLhi : L ≤ 8*D := by
    change 4*cfg.sigma/h ≤ 8*D
    apply (div_le_iff₀ hh).2
    have hl := (div_le_iff₀ (show 0 < 2*D by linarith only [g.dimension])).1 (g.fine_lower.trans hhL)
    nlinarith only [hl]
  have hEq : R^2 = Crad^2*D := by unfold R; rw [mul_pow,Real.sq_sqrt hD]
  have hR : 0 ≤ R := mul_nonneg hCrad (Real.sqrt_nonneg _)
  have hphL : t*h*L ≤ 1 := by
    change t*h*(4*cfg.sigma/h) ≤ _
    have hp : t*h*(4*cfg.sigma/h) = 4*(cfg.sigma*t) := by field_simp
    rw [hp,hSig]
    linarith only [hσ1]
  have hCut' : 8*K/c ≤ R^2 := by
    rw [hEq]
    calc
      _ ≤ 8*(CK*D)/c := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK (by norm_num)) hc.le
      _ = (8*CK/c)*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCut hD
  have hEta : p.eta*h*D ≤ cfg.sigma := by
    have hyp := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt D) (p.eta*D)) hh.le
    have hg := (le_div_iff₀ hν).1 hhU
    nlinarith only [hyp,hg]
  have hEtaT : (p.eta*h*D)*t ≤ p.cSigma :=
    (mul_le_mul_of_nonneg_right hEta ht.le).trans_eq hSig
  have hSmall : (2*Real.exp 2)*p.eta*h*t*R^2 ≤ 1/4 := by
    rw [hEq]
    calc
      _ = ((2*Real.exp 2)*Crad^2)*((p.eta*h*D)*t) := by ring
      _ ≤ ((2*Real.exp 2)*Crad^2)*p.cSigma :=
        mul_le_mul_of_nonneg_left hEtaT (by positivity)
      _ ≤ _ := hTiny
  exact ⟨hh,hhσ.trans (hσU.trans (by norm_num)),hLlo,hLhi,hR,hphL,hCut',hSmall⟩

theorem ProgramConfig.native_clipping_numerical {c : ProgramConfig} {A : ℝ}
    (h : ℝ) (hh : 0 < h) (hη : 0 < c.eta) (hσ : 0 ≤ c.sigma)
    (hσA : c.sigma ≤ A) (hℓ : 0 ≤ c.ell) :
    90*Real.exp 1*((1/c.eta)*h*((c.localRadius h)^2*(16:ℝ)^(-c.ell)))+
      4*(2:ℝ)^(-c.ell) ≤
      (360*Real.exp 1*c.Cclip^2*A+4)*(2:ℝ)^(-c.ell) := by
  have hRatio := c.radius_ratio hh hη hσ
  have hSwap : (1/c.eta)*h*((c.localRadius h)^2*(16:ℝ)^(-c.ell)) =
      ((c.localRadius h)^2*h/c.eta)*(16:ℝ)^(-c.ell) := by ring
  rw [hSwap,hRatio]
  have hdec : (16:ℝ)^(-c.ell) ≤ (2:ℝ)^(-c.ell) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (neg_nonpos.mpr hℓ)
  have hA0 := hσ.trans hσA
  have hNum := mul_le_mul (show 4*c.Cclip^2*c.sigma ≤ 4*c.Cclip^2*A from
    mul_le_mul_of_nonneg_left hσA (by positivity)) hdec (by positivity)
    (show 0≤4*c.Cclip^2*A by positivity)
  have hu := mul_le_mul_of_nonneg_left hNum (show (0:ℝ) ≤ 90*Real.exp 1 by positivity)
  nlinarith only [hu]

theorem ProgramConfig.native_clipping_exponential {c : ProgramConfig} {A p rate : ℝ}
    (h : ℝ) (hh : 0 < h) (hη : 0 < c.eta) (hσ : 0 ≤ c.sigma)
    (hσA : c.sigma ≤ A) (hℓ : 0 ≤ c.ell) (hRate : rate ≤ Real.log 2)
    (hP : rate*c.ell ≤ p*Real.log 16) :
    90*Real.exp 1*((1/c.eta)*h*((c.localRadius h)^2*(16:ℝ)^(-p)))+
      4*(2:ℝ)^(-c.ell) ≤
      (360*Real.exp 1*c.Cclip^2*A+4)*Real.exp (-(rate*c.ell)) := by
  have hRatio := c.radius_ratio hh hη hσ
  have hSwap : (1/c.eta)*h*((c.localRadius h)^2*(16:ℝ)^(-p)) =
      ((c.localRadius h)^2*h/c.eta)*(16:ℝ)^(-p) := by ring
  rw [hSwap,hRatio]
  have h16 : (16:ℝ)^(-p) ≤ Real.exp (-(rate*c.ell)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<16)]
    exact Real.exp_le_exp.mpr (by nlinarith only [hP])
  have h2 : (2:ℝ)^(-c.ell) ≤ Real.exp (-(rate*c.ell)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hRate hℓ])
  have hA0 := hσ.trans hσA
  have hNum := mul_le_mul (show 4*c.Cclip^2*c.sigma ≤ 4*c.Cclip^2*A from
    mul_le_mul_of_nonneg_left hσA (by positivity)) h16 (by positivity)
    (show 0≤4*c.Cclip^2*A by positivity)
  have hu := mul_le_mul_of_nonneg_left hNum (show (0:ℝ) ≤ 90*Real.exp 1 by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 4 by norm_num)]

end SqrtDiffusion.Algorithm.Digestion
