import SqrtDiffusion.November.PersistenceScheduledJacobianCap
import SqrtDiffusion.November.PersistenceLogBudget

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- The November intrinsic dimension and literal rounded grid, with the
confidence budget reduced to an absolute bound and an ambient logarithm. -/
theorem persistence_intrinsic_visit_cap (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a U η p ch δ CM : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 64≤p) (he : η∈Ioc 0 1) (hc : 0<ch)
    (hδ : 0<δ) (dimension : 1≤Fintype.card ι)
    (hconf : 2≤4*U) (cutTime : a+U≤ -log δ/2)
    (tiny : ch≤(1/16200000:ℝ)^2) (confidence : 4*log (Fintype.card ι : ℝ)≤p)
    (A : ℕ) (large : 4000000≤(A:ℝ))
    (reserve : 194560000000000*(2*(A:ℝ)+3)≤CM*ch) :
    let d := intrinsicDimension (Fintype.card ι) δ π₀.support
    let d1 := d+p
    let σ := ch/(4*p)
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d1) (sqrt d1)))⌋₊
    let b := site a hf N
    let hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (Nat.cast_nonneg N)))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun r ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab ω) r
    let f := rebuiltPhysicalFields π₀ hD hm he.1.le hab (sqrt (1-1/64))
    let F := visitCovariance π₀ hD hm he.1.le hab
    let M := prescribedCap CM U (step hf J) J p d
    let ε := (2+6*(exp 1+1))*exp (-p)
    ∀ (est : (E × VectorPath a b ι)→ℕ→ℝ) (bad : Set (E × VectorPath a b ι)),
    (∀ r∈Icc a b,P.map (Z r)=outputLaw π₀ r) →
    (∀ t∈Icc 0 U,f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ ω∉bad,∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) ω+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    P.real {ω | M<fullVisits N J hf σ (est ω)}≤
      P.real bad+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*U)) := by
  intro d
  have lo : 1≤d := one_le_intrinsicDimension _ _ _
  have hi : d≤(Fintype.card ι:ℝ) := intrinsicDimension_le_dimension dimension δ π₀.support
  have npos : 0<(Fintype.card ι:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one dimension)
  exact persistence_scheduled_visit_cap π₀ hD hm (by linarith : 1≤p) he hc (zero_le_one.trans lo) hδ
    (le_refl d) hconf cutTime tiny (persistence_log_budget npos (zero_le_one.trans lo) hi hp confidence) A large reserve

end SqrtDiffusion.November
