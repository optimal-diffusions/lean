import SqrtDiffusion.Algorithm.NovemberPaperPhysicalCapGlue
import SqrtDiffusion.Algorithm.NovemberPhysicalSelectorVisitCharge

/-! Feed the checked physical cap to the analytic panel comparator on
the literal civil clock, selector, tape and min implementation horizon. -/
open MeasureTheory Set Real SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open GaussianSelector
variable {ι Seed Act : Type} [Fintype ι] [MeasurableSpace Seed] [MeasurableSpace Act]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1400000 in
theorem paper_actual_cap_charge_analytic_clock
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D a b U η L₀ C ch d δ CM σa ξ : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (h₀ : 1≤L₀) (hC : 5≤C) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ prior.support≤d)
    (hconf : 2≤4*U) (hWidth : a+U=b) (endTime : b= -log δ/2)
    (tiny : C*ch≤(1/16200000:ℝ)^2) (confidence : log (60000000*(C*(d+L₀))^2)≤C*L₀)
    (A : ℕ) (large : 4000000*C≤(A:ℝ))
    (reserve : 194560000000000*(2*(A:ℝ)+3)≤CM*ch)
    (oracle : ℝ × E → E) (ho : Measurable oracle) (q : ℕ)
    (T : Measure (ℕ→((Fin q → E) × Seed))) [IsProbabilityMeasure T]
    (hU : U≤L₀) (hdE : d≤exp L₀)
    (htx : exp (-2*L₀)≤ξ^2) (htail : exp (-(4*U))≤ξ^2)
    (hcal : log (52*(2*C/ch+1))≤C-5) :
    let p := C*L₀
    let d1 := d+L₀
    let σ := ch/(4*p)
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d1) (sqrt d1)))⌋₊
    let clock := uniformClock (N:=N) a b
    let hab : a≤b := by linarith only [hconf,hWidth]
    let P := analyticPanelGridLaw prior hD hm he.1.le hab N
    let M := prescribedCap CM U (step hf J) J p d
    ∀ (predict : (State N E × Level J) × Seed → Act), Measurable predict →
    ∀ (pad : Draw J Act),
    let Dr := seededRound (select (J:=J) (q:=q) clock hf σa σ oracle) predict
    let bad := anyRawSelectorFail Dr pad N (fun s =>
      (Prod.map id Prod.fst) ⁻¹' selectorBankBad (J:=J) (q:=q) prior a b σa σ oracle s)
    4*(P.prod T).real {v | siteRun Dr pad v (min M N)≠terminal N}≤
      4*(P.prod T).real bad+8*ξ^2 := by
  subst b
  intro p d1 σ N hf J clock hab P M predict hPredict pad Dr bad
  have hc' : 1≤C := by linarith only [hC]
  have hCap := physical_literalSelector_overflow_charge prior (σa := σa) hD hm h₀ hc' he hc hd hδ intr hconf endTime
    tiny confidence A large reserve oracle ho q T predict hPredict pad hC
    (show (0:ℝ)≤1 by norm_num) (by simpa only [one_mul] using hU) hdE htx htail
    (by simpa only [mul_one] using hcal)
  rw [analyticPanelGridLaw_prod_eq_uniformReverseGridLaw prior hD hm he.1.le hab N T] 
  rw [←siteRun_cap_event_eq Dr pad M]
  exact hCap

end SqrtDiffusion.NovemberGridPadding.SinglePath
