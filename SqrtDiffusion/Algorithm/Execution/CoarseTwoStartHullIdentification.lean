import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHull

/-! # Exact common-reference natural-parameter exponents -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
variable (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)

/-- Positive real logarithms identify the original finite natural-parameter family.
The common Euler-offset tilt has not been restored in this identity. -/
theorem coarseTwoStartHullDensity_eq_natural_ae :
    coarseTwoStartHullDensity prior hJ s h Cstar x n q lam u =ᵐ[Channel.posterior prior s (x false)]
      normalizedDensity (Channel.posterior prior s (x false))
        (fun y => Complex.exp (∑ i : Bool × Option (HullIndex J),
          twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i *
            (channelTestedExponent prior s (x false)
              (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1
              (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ))) := by
  have he := normalizedDensity_interpolationWeight_posterior_ae prior Finset.univ
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (fun i => (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1)
    (fun i => (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2) s (x false)
  have hW : twoPointWeight (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
      (coarseTwoStartDensity prior hJ s h Cstar x n) =
      interpolationWeight Finset.univ (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
        (fun i => llr (coarseTwoStartLaw prior hJ s h Cstar x n i)
          (Channel.posterior prior s (x false))) := by
    funext y
    simp only [twoPointWeight,coarseTwoStartDensity,Real.log_exp,
      interpolationWeight,interpolationExponent]
  change normalizedDensity (Channel.posterior prior s (x false))
    (twoPointWeight (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
      (coarseTwoStartDensity prior hJ s h Cstar x n)) =ᵐ[_] _
  rw [hW]
  exact he

end SqrtDiffusion.Algorithm.Execution
