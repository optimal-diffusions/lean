import SqrtDiffusion.November.PersistencePhysicalTwoTime

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- Physical visit cap with the aligned-window mean supplied by the actual
two-time law. The reverse-prefix identities, marginal law and selector
upper comparison are displayed separately. -/
theorem physical_visit_cap_of_jacobian (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a η p ch d d1 Q β Cclip Cn δ hf CM : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (N J A : ℕ) (hh : 0<hf) (hA : 16<(A:ℝ)) (dim : d+p≤d1)
    (hq : 4≤Q) (βp : 0<β) (βb : β≤1) (amp : 4≤Q*β)
    (mesh : ch≤1/(1024*Q^2)) (tune : 72*ch*16777216≤1)
    (confidence : 60000000*d1^2≤exp p) (hC : 0<Cclip) (hN : 0≤Cn)
    (clip : 16*(162*Cn*sqrt ch+6*β)≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (nom : 3*sqrt (2*(exp 1*2^2+16/(1/4096:ℝ)^2))≤Cn)
    (high : 8*exp 3*(exp 1*2^2+16/(1/4096:ℝ)^2)≤((A:ℝ)/16)^2)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (cutTime : site a hf N ≤ -log δ/2) (hconf : 2≤4*((N:ℝ)*hf))
    (hbase : 2*(A:ℝ)+3≤CM) (hcal : 194560000000000*(2*(A:ℝ)+3)≤CM*ch)
    (est : (E × VectorPath a (site a hf N) ι) → ℕ → ℝ) (bad : Set (E × VectorPath a (site a hf N) ι)) :
    let b := site a hf N
    let U := (N:ℝ)*hf
    let hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun r ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab ω) r
    let f := rebuiltPhysicalFields π₀ hD hm he.1.le hab (sqrt (1-1/64))
    let F := visitCovariance π₀ hD hm he.1.le hab
    let σ := ch/(4*p)
    let M := prescribedCap CM U (step hf J) J p d
    let ε := (2+6*(exp 1+1))*exp (-p)
    η*d1≤4*σ/step hf J → sqrt d1≤4*σ/step hf J → 4*σ/hf≤2*d1 →
    (∀ r∈Icc a b, P.map (Z r)=outputLaw π₀ r) →
    (∀ t∈Icc 0 U, f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ ω∉bad, ∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) ω+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    P.real {ω | M<fullVisits N J hf σ (est ω)} ≤
      P.real bad+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*U)) := by
  intro b U hab P Z f F σ M ε noise coarse fine laws ids upper
  have p0 : 0<p := by linarith
  have σp : 0<σ := div_pos hc (by positivity)
  have cl : 1≤2+6*(exp 1+1) := by linarith only [exp_pos 1]
  have e : exp (-p)≤ε := le_mul_of_one_le_left (exp_pos _).le cl
  have ep : 0≤ε := (exp_pos _).le.trans e
  have rows := persistence_physical_two_time π₀ hD hm hp he hc hd dim hq βp βb amp mesh tune confidence
    hC hN (Nat.cast_nonneg A) clip energy nom high hδ intr hab cutTime noise coarse fine laws
  apply physical_visit_cap_of_window_means π₀ hD hm he.1.le he.2 N J A hh hc p0 hA hδ cutTime
    intr hconf (e.trans (by linarith only [ep])) hbase hcal est bad laws ids _ upper
  intro j _ s inside _
  exact persistence_aligned_mean P F N J A j hh σp hA inside ep rows

end SqrtDiffusion.November
