import SqrtDiffusion.Algorithm.DigestionUniformLogEnvelope
import SqrtDiffusion.Algorithm.DigestionQueryWork
import SqrtDiffusion.Algorithm.DigestionMaskedNominalMSE

/-! Literal integer cardinalities and the enlarged analysis dimension.
All bounds are for the program's exact rounded counts at the same data. -/
noncomputable section
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
namespace SqrtDiffusion.Algorithm.Digestion

structure Parameters.UniformLedgerSizes (p : Parameters) (d : ℕ) (Csp cPic : ℝ) : Prop where
  dimensionGrowth : (p.config d).D ≤ (1+p.Cstar)*Real.exp (p.baseLog d)
  retainedLog : Real.log (2+4*(p.config d).D) ≤ 2*(p.ell d/Csp)
  bankLog : Real.log (p.config d).D ≤ p.ell d
  depth : (p.scaleCount d:ℝ)+1 ≤ 3*p.ell d
  fineCount : (p.gridCount d:ℝ) ≤ (1+1/p.cSigma)*(p.config d).D*(p.ell d)^2
  bankCountLower : p.ell d ≤ (p.selectorCount d:ℝ)
  bankCountUpper : (p.selectorCount d:ℝ) ≤ (p.Csel+1)*p.ell d
  nCells : (fullHorizonPaidCount (p.config d).m (p.config d).Jp:ℝ) ≤
    paperPredictorCubic p.CJ p.Cr p.Cm*(p.ell d)^3
  nPicard : (⌈cPic*(p.ell d/Csp)⌉₊ : ℝ)+1 ≤ (cPic/Csp+2)*p.ell d

set_option maxHeartbeats 800000 in
theorem Parameters.uniform_ledger_sizes (p : Parameters) {d : ℕ}
    (g : p.GridSetup d) (hd : 1 ≤ d) (hdsd : p.ds ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/2)
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm)
    (hCs : 1 ≤ p.Csel) {Csp cPic : ℝ} (hsp : 2 ≤ Csp) (hPic : 0 ≤ cPic)
    (hConfidence : 96*Csp^2 ≤ p.Cstar) :
    p.UniformLedgerSizes d Csp cPic := by
  let c := p.config d
  let L := p.baseLog d
  let e := p.ell d
  have hC : 1 ≤ p.Cstar := by
    have hS : (1:ℝ) ≤ Csp := by linarith only [hsp]
    nlinarith only [hConfidence,one_le_pow₀ (n:=2) hS]
  have hsp1 : 1 ≤ Csp := by linarith only [hsp]
  have hsp0 : 0 < Csp := zero_lt_one.trans_le hsp1
  have he0 := zero_le_one.trans g.confidence
  obtain ⟨hL,_,hExp,hT,_,hηLo,hηHi,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have hD := p.native_dimension_growth hdsd (zero_le_one.trans hC) hExp
  have hRet : Real.log (2+4*c.D) ≤ 2*(e/Csp) :=
    native_retained_log_reserve g.dimension hD hL hsp1 hConfidence
  have hBankLog : Real.log c.D ≤ e := by
    have hcd0 : 0 < c.D := zero_lt_one.trans_le g.dimension
    have h := Real.log_le_log hcd0 (by nlinarith only [g.dimension] : c.D ≤ 2+4*c.D)
    have hdec : 2*(e/Csp) ≤ e := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hsp0).2 (by nlinarith only [mul_le_mul_of_nonneg_left hsp he0])
    exact h.trans (hRet.trans hdec)
  have hLow : (1/2:ℝ) ≤ c.b-c.a := (by linarith only [Real.log_two_gt_d9] :
    (1/2:ℝ) ≤ Real.log 2).trans hT
  have hSigmaUp : c.sigma ≤ 1/2 := (div_le_self hσ.le g.confidence).trans hσ1
  have hStart : c.sigma ≤ (c.b-c.a)*c.D := by
    have h := mul_le_mul_of_nonneg_left g.dimension (sub_nonneg.mpr g.time.le)
    exact hSigmaUp.trans (hLow.trans (by simpa only [mul_one] using h))
  have hGeometry := p.nativeGridGeometry d g.time g.dimension g.step hη hη1 hStart
  obtain ⟨_,_,_,_,_,_,_,_,hJ⟩ := hGeometry
  have hDepth := native_dyadic_depth_reserve g.dimension g.confidence hBankLog hJ
  have hQlo : e ≤ (p.selectorCount d:ℝ) :=
    (le_mul_of_one_le_left he0 hCs).trans (Nat.le_ceil (p.Csel*e))
  have hQhi : (p.selectorCount d:ℝ) ≤ (p.Csel+1)*e := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hCs) he0)).le
    change (p.selectorCount d:ℝ) ≤ p.Csel*e+1 at h
    linarith only [h,g.confidence]
  have hLe : L ≤ e := by
    change L ≤ p.Cstar*L
    exact le_mul_of_one_le_left (by linarith only [hL]) hC
  have hHi : Real.log (Real.exp 1/p.eta) ≤ 2*e :=
    hηHi.trans (mul_le_mul_of_nonneg_left hLe (by norm_num))
  have hCells : (fullHorizonPaidCount c.m c.Jp:ℝ) ≤ paperPredictorCubic p.CJ p.Cr p.Cm*e^3 := by
    refine (Nat.cast_le.mpr (show fullHorizonPaidCount c.m c.Jp ≤ paperPredictorCells
      p.CJ p.Cr p.Cm p.eta from Nat.sub_le _ _)).trans ?_
    exact paper_predictor_cells_le_cubic hCJ hCr hCm hηLo hHi
  have hK : (⌈cPic*(e/Csp)⌉₊ : ℝ)+1 ≤ (cPic/Csp+2)*e := by
    have hk := (Nat.ceil_lt_add_one (mul_nonneg hPic (div_nonneg he0 hsp0.le))).le
    have h : cPic*(e/Csp) = (cPic/Csp)*e := by ring
    nlinarith only [hk,h,g.confidence]
  exact ⟨hD,hRet,hBankLog,hDepth,p.native_fine_grid_count_upper d g hσ,hQlo,hQhi,hCells,hK⟩

end SqrtDiffusion.Algorithm.Digestion
