import SqrtDiffusion.CurrentUpper.Count.DeterministicBudget

/-! The late confidence choice yields the printed half ceiling on every raw execution. -/
noncomputable section
open Real SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
namespace SqrtDiffusion.CurrentUpper.Count

theorem deterministic_source_budget_half (p : Parameters) {d : ℕ}
    (hd : 1 ≤ d) (hds : 1 ≤ p.ds) (hdsd : p.ds ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/2)
    (hCJ : 0 ≤ p.CJ) (hCr : 0 ≤ p.Cr) (hCm : 0 ≤ p.Cm) (hCs : 0 ≤ p.Csel)
    (hCK : 0 ≤ p.CK) (hCO : 0 ≤ p.CO) (hC : 64 ≤ p.Cstar)
    (hReserve : 2*sourceQueryCoefficient p≤p.Cstar) :
    (p.rawBudget d:ℝ)≤(1/2:ℝ)*(p.ell d)^6*(sqrt p.ds+p.eta*p.ds) := by
  have hh:=deterministic_source_budget p hd hds hdsd hη hη1 hδ hδ1 hε hε1
    hσ hσ1 hCJ hCr hCm hCs hCK hCO hC
  have hL:=(p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1).1
  have hL0 : 0≤p.baseLog d:=by linarith only [hL]
  have hC0 : 0≤p.Cstar:=by linarith only [hC]
  have he0 : 0≤p.ell d:=mul_nonneg hC0 hL0
  have hs : 0≤sqrt p.ds+p.eta*p.ds:=by positivity
  calc
    _≤sourceQueryCoefficient p*(p.ell d)^5*p.baseLog d*(sqrt p.ds+p.eta*p.ds):=hh
    _≤(p.Cstar/2)*(p.ell d)^5*p.baseLog d*(sqrt p.ds+p.eta*p.ds):=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hReserve]) (pow_nonneg he0 _)) hL0) hs
    _=_:=by unfold Parameters.ell Parameters.baseLog; ring

theorem source_native_trace_rawBudget (p : Parameters) {d : ℕ}
    (hab : (p.config d).a<(p.config d).b) (hN : 0<p.gridCount d)
    (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
    (w : (p.config d).NativeTape d (p.gridCount d) (p.scaleCount d) (p.selectorCount d))
    {y : EuclideanSpace ℝ (Fin d)} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((sourceNativeSampler (p.config d) d (p.gridCount d) (p.scaleCount d)
      (p.selectorCount d) hab hN hm hr).program w) y tr) :
    tr.length≤p.rawBudget d :=
  sourceNativeSampler_trace_bound (p.config d) hab hN hm hr w ht

end SqrtDiffusion.CurrentUpper.Count
