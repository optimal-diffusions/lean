import SqrtDiffusion.November.PersistencePrefixClock

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- On the same physical path the absolute integral, clipped weight, and
chain-rule term give the rebuilt elapsed drift pointwise, including the
strict comparison at the clipping level. -/
theorem persistence_absolute_prefix_drift (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (rate q u : ℝ) (ω : E × VectorPath a b ι) :
    let Z := fun r => forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab ω) r
    let F := fun r => sqrt (covarianceEnergy π₀ r (Z r))
    let A := rate*(∫ r in a..u,F r)
    let W := exp (min A (2*q))
    let V := occupationPotential π₀ (1/64) (sqrt (1-1/64)) u (Z u)
    let G := occupationGenerator π₀ η (1/64) (sqrt (1-1/64)) (u,Z u)
    let f := rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))
    f.weight rate q (u-a) ω=W ∧ f.potential (u-a) ω=V ∧
    f.drift rate q (u-a) ω=W*G+(if A<2*q then rate*W*F u else 0)*V := by
  intro Z F A W V G f
  have inv : a+(u-a)=u := by ring
  have integral : (∫ r in 0..(u-a), f.speed r ω)=∫ r in a..u,F r := by
    change (∫ r in 0..(u-a), F (a+r))=_
    simpa only [add_zero,inv] using intervalIntegral.integral_comp_add_left (a:=0) (b:=u-a) F a
  have weight : f.weight rate q (u-a) ω=W := by
    change exp (min (rate*(∫ r in 0..(u-a), f.speed r ω)) (2*q))=_
    rw [integral]
  have potential : f.potential (u-a) ω=V := by
    change occupationPotential π₀ _ _ (a+(u-a)) (Z (a+(u-a)))=_
    rw [inv]
  have speed : f.speed (u-a) ω=F u := by change F (a+(u-a))=F u;rw [inv]
  have gen : f.generator (u-a) ω=G := by
    change occupationGenerator π₀ η _ _ (a+(u-a),Z (a+(u-a)))=_
    rw [inv]
  refine ⟨weight,potential,?_⟩
  simp only [RebuiltOccupationFields.drift,RebuiltOccupationFields.slope,integral,weight,potential,speed,gen,A]
  split <;> ring

end SqrtDiffusion.November
