import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Posterior.NormalizedExponentRestoration

/-! # Exact raw weights, partitions, and normalized densities of the spatial chord -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
variable (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)

/-- The unnormalized common-reference finite-family exponential, before Euler restoration. -/
def coarseTwoStartNaturalWeight (y : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (∑ i : Bool × Option (HullIndex J),
    twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i *
      (channelTestedExponent prior s (x false)
        (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1
        (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ))

/-- Every raw normalization factor is explicit; none of these is a moment surrogate. -/
structure CoarseTwoStartDensityIdentification (P : EulerTiltParameter ι) : Prop where
  natural_partition_ne_zero : partition (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u)≠0
  raw_factor : (fun y => Complex.exp (channelComplexTiltExponent prior s (x false) P y))
    =ᵐ[Channel.posterior prior s (x false)] (fun y =>
      partition (Channel.posterior prior s (x false))
        (coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u) *
          coarseTwoStartOffsetWeight prior hJ s h Cstar x n q lam u y)
  partition_factor : channelComplexTiltPartition prior s (x false) P =
    partition (Channel.posterior prior s (x false))
      (coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u) *
        coarseTwoStartOffsetPartition prior hJ s h Cstar x n q lam u
  raw_integrable : Integrable (fun y => Complex.exp
    (channelComplexTiltExponent prior s (x false) P y)) (Channel.posterior prior s (x false))
  raw_partition_ne_zero : channelComplexTiltPartition prior s (x false) P≠0
  density_eq : coarseTwoStartOffsetDensity prior hJ s h Cstar x n q lam u
    =ᵐ[Channel.posterior prior s (x false)] channelComplexTiltDensity prior s (x false) P

/-- Generic algebraic adapter. Public chord suppliers below prove its exponent premise literally. -/
theorem coarseTwoStart_density_identification_of_exponent (P : EulerTiltParameter ι)
    (hexp : ∀ y, Complex.exp (channelComplexTiltExponent prior s (x false) P y)=
      coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u y *
        Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (h1 : (∫ y, coarseTwoStartHullDensity prior hJ s h Cstar x n q lam u y
      ∂Channel.posterior prior s (x false))=1)
    (hi : Integrable (coarseTwoStartOffsetWeight prior hJ s h Cstar x n q lam u)
      (Channel.posterior prior s (x false)))
    (hn : coarseTwoStartOffsetPartition prior hJ s h Cstar x n q lam u≠0) :
    CoarseTwoStartDensityIdentification prior hJ s h Cstar x n q lam u P := by
  have hae := coarseTwoStartHullDensity_eq_natural_ae prior hJ s h Cstar x n q lam u
  have hf := normalizedDensity_restoration_factors (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u)
    (fun y => Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (coarseTwoStartHullDensity prior hJ s h Cstar x n q lam u) hae h1
  have hc := integrable_rawWeight_restoration (Channel.posterior prior s (x false))
    (coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u)
    (fun y => Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y))
    (coarseTwoStartHullDensity prior hJ s h Cstar x n q lam u) hae h1 hi hn
  have he : (fun y => Complex.exp (channelComplexTiltExponent prior s (x false) P y))=
      (fun y => coarseTwoStartNaturalWeight prior hJ s h Cstar x n q lam u y *
        Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y)) := funext hexp
  refine ⟨hf.1,?_,?_,?_,?_,?_⟩
  · rw [he];exact hf.2.1
  · change partition _ _ = _
    rw [he];exact hf.2.2.1
  · rw [he];exact hc.1
  · change partition _ _ ≠ 0
    rw [he];exact hc.2
  · unfold channelComplexTiltDensity
    rw [he];exact hf.2.2.2

/-- The original startup weights identify the genuine canonical spatial chord at time s.
This deliberately does not evaluate a panel's analytic extension at s. -/
theorem coarseTwoStart_startup_exponent_identity (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s (x false)
      (channelComplexRealParameter 0 (lam • (x true-x false))) y =
      (∑ i : Bool × Option (HullIndex J),
        twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q (s:ℂ)) lam i *
          (channelTestedExponent prior s (x false)
            (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1
            (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ)) +
      coarseTwoStartOffsetExponent prior s h x lam (s:ℂ) y := by
  rw [coarseTwoStart_hullWeights_startup,coarseTwoStart_offset_exponent_startup]
  simp [Fintype.sum_prod_type,Fintype.sum_option,
    twoStartHullWeight,coarseHullVertex,channelTestedExponent,channelComplexTiltExponent_real,
    channelEulerTiltExponent,channelEulerExponent,channelPosteriorPairDisplacement,
    inner_sub_left,inner_smul_left,Complex.ofReal_mul]

end SqrtDiffusion.Algorithm.Execution
