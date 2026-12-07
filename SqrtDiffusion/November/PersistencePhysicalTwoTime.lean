import SqrtDiffusion.November.PersistenceBudgetedWindow
import SqrtDiffusion.November.PersistenceAlignedAveraging

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The deterministic-time persistence input in the actual manuscript range
of thresholds, with the low-time marginal supplied by the shared reverse law. -/
theorem persistence_physical_two_time (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a b η p ch d d1 Q β Cclip Cn A δ hf hc : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (he : η∈Ioc 0 1) (hc₀ : 0<ch) (hd : 0≤d)
    (dim : d+p≤d1) (hq : 4≤Q) (βp : 0<β) (βb : β≤1) (amp : 4≤Q*β)
    (mesh : ch≤1/(1024*Q^2)) (tune : 72*ch*16777216≤1)
    (confidence : 60000000*d1^2≤exp p)
    (hC : 0<Cclip) (hN : 0≤Cn) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*β)≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (nom : 3*sqrt (2*(exp 1*2^2+16/(1/4096:ℝ)^2))≤Cn)
    (high : 8*exp 3*(exp 1*2^2+16/(1/4096:ℝ)^2)≤(A/16)^2)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hab : a≤b) (cutTime : b≤ -log δ/2) :
    let σ := ch/(4*p)
    let F := visitCovariance π₀ hD hm he.1.le hab
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun t ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab ω) t
    η*d1≤4*σ/hc → sqrt d1≤4*σ/hc → 4*σ/hf≤2*d1 →
    (∀ t∈Icc a b,P.map (Z t)=outputLaw π₀ t) →
    TwoTimePersistence P F a b hf hc σ (A/16) ((2+6*(exp 1+1))*exp (-p)) := by
  intro σ F P Z noise coarse fine laws r s L lo up ar rs lag endTime
  have d1p : 1≤d1 := by linarith only [hd,dim,hp]
  have sq : sqrt d1≤L := coarse.trans lo
  have l1 : 1≤L := (Real.one_le_sqrt.mpr d1p).trans sq
  have l2 : d1≤L^2 := (Real.sq_sqrt (zero_le_one.trans d1p)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) sq 2)
  have rb : r≤b := rs.le.trans (lag.trans endTime)
  have hr : r∈Icc a b := ⟨ar,rb⟩
  have marg : visitStateLaw π₀ hD hm he.1.le ar=outputLaw π₀ r := by
    rw [←physical_visit_state_law π₀ hD hm he.1.le ar rb]
    simpa only [Z,forcingExtension_of_mem hab _ hr] using laws r hr
  have row := persistence_budgeted_window π₀ hD hm hp he hc₀ hd dim l1 (noise.trans lo) l2 (up.trans fine)
    hq βp βb amp mesh tune confidence hC hN hA clip energy nom high hδ intr hab ar (sub_pos.mpr rs)
    (by linarith only [lag] : s-r≤4*σ/L) endTime cutTime marg
  simpa only [add_sub_cancel,show A/16*L=A*L/16 by ring] using row

end SqrtDiffusion.November
