import SqrtDiffusion.Algorithm.DigestionNativeRowHellinger
import SqrtDiffusion.Algorithm.DigestionAddressedRow
import SqrtDiffusion.Algorithm.DigestionCorrectorBudget
import SqrtDiffusion.Algorithm.NovemberGridAdmissibleScoreRow

/-! The actual addressed local error estimate at the native calibrated
radius and depth. Only the real Gaussian overflow bound is supplied. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Corrector.November
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1200000 in
theorem ProgramConfig.addressedNativeRow_hellinger (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    {D : ℝ} (hD : 0 ≤ D) (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hσ : 0 ≤ c.sigma)
    (hℓ : 2 ≤ c.ell) (hClip : 0 ≤ c.Cclip) (htiny : 16*c.Cclip^2*c.sigma*c.ell ≤ 1/128)
    (k : Addr N J) (had : admissible k.1 k.2) (l : VisitLabels d) {overflowBudget : ℝ} :
    let x := c.readyAt (d := d) hm hr k
    let h := c.stepAt N k.2
    let hh := c.stepAt_pos hab hN k.2
    let rad := c.localRadius h
    let s := x.s l
    let path := computedGuidePath x.mesh x.weights (x.z l) (x.cache l) (x.node score l)
      (c.readyAt_clock_zero (d := d) hm hr k) (c.readyAt_clock_strict (d := d) hab hN hm hr k)
      x.mweight (Nat.mul_pos (Nat.succ_pos _) hm) hη.le hη1 hh.le
      (c.readyAt_clock_end (d := d) hm hr k).ge
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map (affineReference hh.le hη.le path)
    let V := exactClippingOverflow c.eta rad (fun u y => x.force score c.eta l u-c.eta • y)
      (scoreResidual c.eta (x.force score c.eta l) (fun u y => Channel.posteriorMean prior (s+u) y))
    let R := x.paidKernel c.order score c.eta rad h hh.le
    let : IsMarkovKernel R := x.paidKernel_isMarkov c.order score hs c.eta rad h hh.le
    Integrable V G → (∫ v,V v ∂G) ≤ overflowBudget →
    ∀ M : ℝ, 0 ≤ M →
      rowScore (panelTrAll prior hD hMom hη.le c.b)
        (posteriorScoreError prior (Oracle.normalizedField score)) s (s+h) l.1 ≤ ENNReal.ofReal M →
      squaredHellinger (reverseTransitionKernel (a := s) (b := s+h)
        prior hD hMom hη.le (le_add_of_nonneg_right hh.le) l.1) (R l) ≤
      (90*Real.exp 1*overflowBudget+4*(2:ℝ)^(-c.ell)) + (4*(1+c.eta)^2/c.eta)*M := by
  intro x h hh rad s path G V R hR hInt hOverflow M hM hScore
  have hhEnd : s+h ≤ c.b := by
    have he : uniformClock c.a c.b (nextSite k.1 k.2) = s+h :=
      physicalTime_nextSite_of_admissible c.a ((c.b-c.a)/N) k.1 k.2 had
    rw [← he]
    exact (uniformClock_mem hN hab.le _).2
  have hRadius : 0 ≤ rad := mul_nonneg hClip (Real.sqrt_nonneg _)
  have hNum := (c.corrector_budget hh hη hσ (by linarith) hClip htiny).1
  have H := x.nativeReverseRow_hellinger l c.order c.ell prior score hs hD hMom
    hη hη1 hh hRadius hhEnd hℓ (Nat.le_ceil _)
    (c.readyAt_clock_zero (d := d) hm hr k) (c.readyAt_clock_strict (d := d) hab hN hm hr k)
    (Nat.mul_pos (Nat.succ_pos _) hm) (c.readyAt_clock_end (d := d) hm hr k).ge
    hNum hM hScore hInt
  refine H.trans ?_
  change 90*Real.exp 1*(∫ v,V v ∂G)+4*((1+c.eta)^2*M/c.eta)+4*(2:ℝ)^(-c.ell) ≤ _
  have hOver := mul_le_mul_of_nonneg_left hOverflow
    (show 0 ≤ 90*Real.exp 1 by positivity)
  have hAlg : 4*((1+c.eta)^2*M/c.eta) = (4*(1+c.eta)^2/c.eta)*M := by ring
  rw [hAlg]
  linarith only [hOver]

end SqrtDiffusion.Algorithm.Digestion
