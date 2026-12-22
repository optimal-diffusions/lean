import SqrtDiffusion.CurrentUpper.Count.TraceBudget

/-! The literal deterministic half ceiling holds for the actual raw source sampler on every reply path. -/
noncomputable section
open Real SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
namespace SqrtDiffusion.CurrentUpper.Count
variable (p : Parameters) {d : ℕ}
    (hd : 1 ≤ d) (hds : 1 ≤ p.ds) (hdsd : p.ds ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/2)
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm) (hCs : 0 ≤ p.Csel)
    (hCK : 0 ≤ p.CK) (hCO : 0 ≤ p.CO) (hC : 64 ≤ p.Cstar)
    (hReserve : 2*sourceQueryCoefficient p≤p.Cstar)

include hd hds hdsd hη hη1 hδ hδ1 hε hε1 hσ hσ1 hCJ hCr hCm hCs hCK hCO hC hReserve

theorem source_native_trace_half
    (hab : (p.config d).a<(p.config d).b) (hN : 0<p.gridCount d)
    (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
    (w : (p.config d).NativeTape d (p.gridCount d) (p.scaleCount d) (p.selectorCount d))
    {y : EuclideanSpace ℝ (Fin d)} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((sourceNativeSampler (p.config d) d (p.gridCount d) (p.scaleCount d)
      (p.selectorCount d) hab hN hm hr).program w) y tr) :
    (tr.length:ℝ)≤(1/2:ℝ)*(p.ell d)^6*(sqrt p.ds+p.eta*p.ds) := by
  exact (Nat.cast_le.mpr (source_native_trace_rawBudget p hab hN hm hr w ht)).trans
    (deterministic_source_budget_half p hd hds hdsd hη hη1 hδ hδ1 hε hε1
      hσ hσ1 hCJ hCr hCm hCs hCK hCO hC hReserve)

theorem source_native_run_half
    (hab : (p.config d).a<(p.config d).b) (hN : 0<p.gridCount d)
    (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : (p.config d).NativeTape d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)) :
    ((run score ((sourceNativeSampler (p.config d) d (p.gridCount d) (p.scaleCount d)
      (p.selectorCount d) hab hN hm hr).program w)).2.length:ℝ)≤
      (1/2:ℝ)*(p.ell d)^6*(sqrt p.ds+p.eta*p.ds) := by
  exact source_native_trace_half p hd hds hdsd hη hη1 hδ hδ1 hε hε1
    hσ hσ1 hCJ hCr hCm hCs hCK hCO hC hReserve hab hN hm hr w (run_replies score _)

end SqrtDiffusion.CurrentUpper.Count
