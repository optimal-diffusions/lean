import SqrtDiffusion.November.PhysicalGammaTruncation
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open scoped ProbabilityTheory
/-- The exact joint moment sufficient for the manuscript's truncated
posterior fourth moment. The order k is selectable at each confidence. -/
theorem physical_gammaTail_markov (π₀ : Measure E) [IsProbabilityMeasure π₀] (u D : ℝ) (hD : 0<D) (k : ℕ) :
    D^k*(∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u) ≤
      ∫ p : E × E,‖posteriorFluctuation π₀ u p.1 p.2‖^(2*(k+2)) ∂jointLaw π₀ u := by
  let U := fun p : E × E ↦ posteriorFluctuation π₀ u p.1 p.2
  let R := fun p : E × E ↦ if D<‖U p‖^2 then ‖U p‖^4 else 0
  have mu : Measurable U := by
    unfold U
    exact (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have it : Integrable R (jointLaw π₀ u) := (integrable_joint_fluctuation_moment π₀ u 4).indicator (measurableSet_lt measurable_const (mu.norm.pow_const 2))
  have ii := it
  rw [←posterior_disintegration π₀ u] at ii
  have eq : (∫ z,physicalGammaTail π₀ D u z ∂outputLaw π₀ u)=∫ p,R p ∂jointLaw π₀ u := by
    rw [←posterior_disintegration,Measure.integral_compProd ii]
    rfl
  rw [eq,←integral_const_mul]
  apply integral_mono (it.const_mul _) (integrable_joint_fluctuation_moment π₀ u _)
  intro p
  change D^k*(if D<‖U p‖^2 then ‖U p‖^4 else 0)≤‖U p‖^(2*(k+2))
  rw [Nat.mul_add,pow_add,pow_mul]
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le h.le k) (by positivity)
  · rw [mul_zero];positivity

end SqrtDiffusion.November