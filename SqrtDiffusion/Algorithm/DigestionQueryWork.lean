import SqrtDiffusion.Algorithm.DigestionVisitWork

/-! Checked polynomial logarithmic query bound for the literal two-regime
cap, with all scalar schedule hypotheses visible. No prior or score
assumption is needed for the deterministic counted-reply part. -/
noncomputable section
open Real
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.localRowWork_le_ell_localSquared (p : Parameters) (d : ℕ) {L : ℝ}
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm) (hCs : 0 ≤ p.Csel)
    (hL : 1 ≤ L) (hLe : L ≤ p.ell d)
    (hlog1 : 1 ≤ Real.log (Real.exp 1/p.eta)) (hlog2 : Real.log (Real.exp 1/p.eta) ≤ 2*L) :
    let c := p.config d
    ((1 + p.selectorCount d + c.Jp*c.m + c.order : ℕ):ℝ) ≤
      (5+p.Csel+paperPredictorCubic p.CJ p.Cr p.Cm)*(p.ell d)*L^2 := by
  intro c
  let e := p.ell d
  have he : 1 ≤ e := hL.trans hLe
  have he0 : 0 ≤ e := zero_le_one.trans he
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  have heL : e ≤ e*L^2 := le_mul_of_one_le_right he0 hL2
  have h0 : 1 ≤ e*L^2 := he.trans heL
  have hNP : ((c.Jp*c.m : ℕ):ℝ) ≤ paperPredictorCubic p.CJ p.Cr p.Cm*L^3 := by
    refine (Nat.cast_le.mpr ?_).trans (paper_predictor_cells_le_cubic hCJ hCr hCm hlog1 hlog2)
    change c.Jp*c.m ≤ (c.Jp+1)*c.m
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hCR : 0 ≤ paperPredictorCubic p.CJ p.Cr p.Cm := by unfold paperPredictorCubic; positivity
  have hNP' : ((c.Jp*c.m : ℕ):ℝ) ≤ paperPredictorCubic p.CJ p.Cr p.Cm*(e*L^2) := by
    exact hNP.trans (mul_le_mul_of_nonneg_left (by
      rw [pow_succ',pow_two L]
      exact mul_le_mul_of_nonneg_right hLe (by positivity)) hCR)
  have hs : (p.selectorCount d:ℝ) ≤ (p.Csel+1)*e := by
    have H := (Nat.ceil_lt_add_one (mul_nonneg hCs he0)).le
    change (⌈p.Csel*e⌉₊:ℝ) ≤ _
    nlinarith only [H,he]
  have hC : (c.order:ℝ) ≤ 3*e := by
    have H := (Nat.ceil_lt_add_one (show 0≤2*e by positivity)).le
    change (⌈2*e⌉₊:ℝ) ≤ _
    linarith only [H,he]
  have hs' := hs.trans (mul_le_mul_of_nonneg_left heL (by positivity : 0 ≤ p.Csel+1))
  have hC' := hC.trans (mul_le_mul_of_nonneg_left heL (by norm_num : 0 ≤ (3:ℝ)))
  push_cast at hNP' ⊢
  change 1 + (p.selectorCount d:ℝ) + (c.Jp:ℝ)*(c.m:ℝ) + c.order ≤
    (5+p.Csel+paperPredictorCubic p.CJ p.Cr p.Cm)*e*L^2
  nlinarith only [h0,hs',hNP',hC']

/-- Multiply the actual raw row ceiling by the actual visit ceiling. This
uses no stochastic stopping or expected-query replacement. -/
theorem Parameters.rawBudget_work_of_visit_geometry (p : Parameters) (d : ℕ) {L : ℝ}
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm) (hCs : 0 ≤ p.Csel)
    (hL : 1 ≤ L) (hLe : L ≤ p.ell d) (hlog1 : 1 ≤ Real.log (Real.exp 1/p.eta))
    (hlog2 : Real.log (Real.exp 1/p.eta) ≤ 2*L)
    (hds : 1 ≤ p.ds) (hη : 0 ≤ p.eta) (hσ : 0 < p.cSigma)
    (hCK : 0 ≤ p.CK) (hCO : 0 ≤ p.CO) :
    let c := p.config d
    let T := c.b-c.a
    let hc := c.hc (p.gridCount d) (p.scaleCount d)
    0 ≤ T → T ≤ p.ell d → 0 < hc →
    hc⁻¹ ≤ (2/p.cSigma)*p.ell d*max (sqrt c.D) (p.eta*c.D) →
    (p.scaleCount d:ℝ) ≤ 2*p.ell d →
    (¬(1 ≤ T ∧ 8*T^2 ≤ p.ds) → p.ds ≤ 8*(p.ell d)^2) →
    let CV := max (1+4/p.cSigma) (1+p.CK*(4/p.cSigma+2+10*p.CO/p.cSigma))
    let CR := 5+p.Csel+paperPredictorCubic p.CJ p.Cr p.Cm
    (p.rawBudget d:ℝ) ≤ CV*CR*(p.ell d)^5*L*(sqrt p.ds+p.eta*p.ds) := by
  intro c T hc hT hTe hh hInv hJ hShort CV CR
  have hVisit := visitCap_work hT hTe (hL.trans hLe) hds hη hσ hh hCK hCO hInv hJ hShort
    (show p.gridCount d = ⌈T*(p.ds+p.ell d)/(p.cSigma/p.ell d)⌉₊ from rfl)
  have hRow := p.localRowWork_le_ell_localSquared d hCJ hCr hCm hCs hL hLe hlog1 hlog2
  have hCV : 0 ≤ CV := le_trans (by positivity : 0 ≤ 1+4/p.cSigma) (le_max_left _ _)
  have he₀ : 0 ≤ p.ell d := zero_le_one.trans (hL.trans hLe)
  have hds₀ : 0 ≤ p.ds := zero_le_one.trans hds
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hProd := mul_le_mul hVisit hRow (Nat.cast_nonneg _) (by positivity :
    0 ≤ CV*(p.ell d)^3*(sqrt p.ds+p.eta*p.ds))
  change ((c.cap (p.gridCount d) (p.scaleCount d)*
    (1+p.selectorCount d+c.Jp*c.m+c.order):ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  refine hProd.trans ?_
  have hCR : 0 ≤ CR := by unfold CR paperPredictorCubic; positivity
  have hTails : 0 ≤ sqrt p.ds+p.eta*p.ds := by positivity
  calc
    _ = (CV*CR*(p.ell d)^4*L*(sqrt p.ds+p.eta*p.ds))*L := by ring
    _ ≤ (CV*CR*(p.ell d)^4*L*(sqrt p.ds+p.eta*p.ds))*p.ell d :=
      mul_le_mul_of_nonneg_left hLe (by positivity)
    _ = _ := by ring

end SqrtDiffusion.Algorithm.Digestion
