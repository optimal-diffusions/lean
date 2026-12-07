import SqrtDiffusion.Algorithm.DigestionOuterConfidence

/-! Both the true bank probability and its weighted estimate are at the
actual fixed-a query, and consume only the stated heat score risk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
theorem Parameters.native_bank_site_source (p : Parameters) {d : ℕ}
    (g : p.GridSetup d) {Csp cPic : ℝ} (sizes : p.UniformLedgerSizes d Csp cPic)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (hη : 0 < p.eta) (hδ : 0 < p.delta) {εsc : ℝ} (hRisk : HeatScoreRisk prior p.delta score εsc)
    (hIntr : Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support ≤ p.ds)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1)
    (hEll : 2 ≤ p.ell d) (hlogσ : -Real.log p.cSigma ≤ p.ell d)
    (hBankTail : Real.sqrt (2*nativeBankMomentConstant)*Real.exp (-(p.ell d)) ≤ 1/24)
    (hSmallA : 4*p.cSigma ≤ min (1/(32*nativeBankRadiusCoefficient 17)) ((1/32:ℝ)/8))
    (hSmallB : 4*p.cSigma ≤ (1/8:ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient 17))
    (s : Site (p.gridCount d)) (hLive : s.val < p.gridCount d) :
    let cfg := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let q := p.selectorCount d
    let ell := p.ell d
    let hf := cfg.hf N
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let D' := 4*cfg.D
    let β := gaussianSiteSourceBudget J q prior oracle cfg.a cfg.b (siteCoefficient (J:=J) hf cfg.precision s)
      cfg.sigma D' 17 ell ell (2*ell) 1 s
    ((Channel.outputLaw prior (uniformClock cfg.a cfg.b s)).prod (probeLaw (ι := Fin d) q))
      (fixedBankBad (J:=J) prior cfg.a cfg.b cfg.precision cfg.sigma oracle s) ≤ β ∧
    β ≤ actualSelectorNum q ell 1+ENNReal.ofReal (availableWeight J hf s)*
      (ENNReal.ofReal (nativeBankFactor 17 p.cSigma*ell^3/p.eta)*ENNReal.ofReal (εsc^2)) := by
  intro cfg N J q ell hf oracle D' β
  let a := cfg.a
  let b := cfg.b
  have ht : b ≤ -Real.log p.delta/2 := le_rfl
  have hMSE : ∀ u ∈ Icc a b,
      (∫⁻ z, learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ ENNReal.ofReal (εsc^2) :=
    fun u hu => posteriorScoreError_le_of_heatScoreRisk hδ (hu.2.trans ht) hRisk
  have hQ : 0 < q :=
    Nat.cast_pos.mp ((by norm_num : (0:ℝ)<2).trans_le (hEll.trans sizes.bankCountLower))
  have hD' : 1 ≤ D' := by
    change 1 ≤ 4*cfg.D
    linarith only [g.dimension]
  have hD : 0 < cfg.D := zero_lt_one.trans_le g.dimension
  have hkD : ell ≤ 1*D' := by
    change ell ≤ 1*(4*(p.ds+ell))
    have hds := (Channel.one_le_intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support).trans hIntr
    linarith only [hds,hEll]
  have hΘ : 16*Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support+ell ≤ 17*D' := by
    have hds := (Channel.one_le_intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support).trans hIntr
    change _ ≤ 17*(4*(p.ds+ell))
    linarith only [hds,hEll,hIntr]
  have hSigma : cfg.sigma ≤ 1 := (div_le_self hσ.le g.confidence).trans hσ1
  obtain ⟨hPrec,hCap,hTime,hpa,hfloor,hsmall,hsmall',hr,hExp,hShift⟩ :=
    p.uniform_native_bank_margins g hσ hσ1 (c:=1) (by norm_num) sizes.bankLog hlogσ
      hBankTail hSmallA hSmallB s hLive
  constructor
  · exact fixedBankBad_le_of_log_precision (J:=J) (q:=q) prior oracle (Oracle.measurable_normalizedField hs)
      (D:=D') (κ:=17) (tail:=ell) (k:=ell) (rate:=2) (L:=2*ell) (c:=1) (bOrd:=1) (floor:=4)
      g.time hPrec g.step hQ hδ ht (by norm_num) hD' hEll (by norm_num) (by norm_num)
      hkD (by norm_num) (by positivity) (by norm_num) hΘ s hLive hpa hfloor
      (by simpa only [nativeBankRadiusCoefficient,mul_one] using hsmall)
      hsmall' hr hExp (by simpa only [mul_one,ProgramConfig.hf] using hShift)
  · have H := fixedBank_source_budget_padded (J:=J) (q:=q) prior oracle
      (D:=cfg.D) (D':=D') (ell:=ell) (σ:=cfg.sigma) (η:=p.eta) (κ:=17) (c:=1)
      g.time hη g.step hSigma hD g.confidence (zero_le_one.trans hD') le_rfl
      (by norm_num) (by norm_num) (ENNReal.ofReal (εsc^2)) hMSE s hLive hCap hTime
    have he : (1+Real.exp (2+64*(17:ℝ)))*576*ell/(p.eta*cfg.sigma^2) =
        nativeBankFactor 17 p.cSigma*ell^3/p.eta :=
      native_fixed_bank_coeff_identity (zero_lt_one.trans_le g.confidence) hη hσ
    have haEq : selectorPrecision cfg.sigma ell cfg.D = cfg.precision := rfl
    rw [he,haEq] at H
    rw [show availableWeight J hf s = step hf (capacity J s.val hLive) by
      simp only [availableWeight,dite_eq_left hLive]]
    simpa only [β,mul_one,hf,ProgramConfig.hf,cfg,N] using H

end SqrtDiffusion.Algorithm.Digestion
