import SqrtDiffusion.Algorithm.DigestionNativeTimeoutLedger
import SqrtDiffusion.Algorithm.DigestionPersistenceMargins
import SqrtDiffusion.Algorithm.DigestionPureSchedule

/-! The only stochastic cap input here is the actual fixed bank's sitewise
ledger. Two-time persistence is supplied for the exact reverse path, and
the occupation term is absorbed by the paper's ε⁴/16 reserve. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.November
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1500000 in
theorem Parameters.native_timeout_of_fixed_bank (p : Parameters) {d : ℕ}
    (hd : 1 ≤ d) (g : p.GridSetup d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hσ : 0 < p.cSigma)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hIntr : Channel.intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support ≤ p.ds)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (pad : Draw (p.scaleCount d) (RetainedVisitData d))
    (A : ℕ) {Cp exc : ℝ} (hCp : 1 ≤ Cp) (hA : 4000000*Cp < A) (hExc : 0 ≤ exc)
    (hCO : 2*48640000000000 ≤ 5*p.CO) (hCK : 2*(2*(A:ℝ)+3) ≤ p.CK)
    (hTiny : 16*Cp^2*p.cSigma ≤ (1/16200000:ℝ)^2)
    (hConf : Real.log (60000000*(4*Cp*(p.ds+p.ell d))^2) ≤ 4*Cp*p.ell d)
    (B : Site (p.gridCount d) → ℝ≥0∞) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let q := p.selectorCount d
    let eTwo := (2+6*(Real.exp 1+1))*Real.exp (-(4*Cp*p.ell d))
    let ds0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    let B₀ := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B₀ (c.nativeSelector_measurable g.time g.count score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let m := c.cap N J
    let X := analyticPanelGridLaw prior ds0 hMom hη.le g.time.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b)
      ds0 hMom hη.le N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal X) m
    (∀ s : Site N, s.val < N →
      ((Channel.outputLaw prior (uniformClock c.a c.b s)).prod (probeLaw (ι := Fin d) q))
        (fixedBankBad (J := J) prior c.a c.b c.precision c.sigma
          (Function.uncurry (Oracle.normalizedField score)) s) ≤ B s) →
    (∑ s : Site N, if s.val < N then B s else 0) ≤ ENNReal.ofReal exc →
    exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤
      exc+((N*(J+1):ℕ):ℝ)*(2*eTwo)+p.epsilon^4/16 := by
  intro c N J q eTwo ds0 B₀ R S P m X exactRows exactHistory hLocal hSum
  have hds : 1 ≤ p.ds :=
    (Channel.one_le_intrinsicDimension (Fintype.card (Fin d)) p.delta prior.support).trans hIntr
  have hd2 : p.ds ≤ c.D := le_add_of_nonneg_right (zero_le_one.trans g.confidence)
  have heT : c.b ≤ -Real.log p.delta/2 := le_rfl
  have hCρ : 1 ≤ 4000000*Cp/16 := by linarith only [hCp]
  have hAρ : 16*(4000000*Cp/16) < A := by linarith only [hA]
  have hE : 0 ≤ eTwo := by unfold eTwo; positivity
  have hTwo := analyticPanel_digest_persistence prior ds0 hMom
    (show p.eta ∈ Ioc 0 1 from ⟨hη,hη1⟩) g.time.le hδ heT hIntr g.confidence
    (zero_le_one.trans hds) hσ hCp g.fine_pos g.coarse_pos hTiny hConf g.fine_lower g.coarse_upper
  have H := c.nativeHistory_timeout_bound g.time g.count J q A pad score hs prior ds0 hMom
    hη hη1 hδ heT hIntr g.step hCρ hAρ hE hExc g.horizon hd2 hCO hCK
    g.coarse_horizon hTwo B hLocal hSum
  have hOcc := p.occupation_timeout_budget hd hε hδ hδ1
  change exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤
    exc+((N*(J+1):ℕ):ℝ)*(2*eTwo)+Real.exp (-(4*(c.b-c.a))) at H
  change Real.exp (-(4*(c.b-c.a))) ≤ p.epsilon^4/16 at hOcc
  linarith only [H,hOcc]

end SqrtDiffusion.Algorithm.Digestion
