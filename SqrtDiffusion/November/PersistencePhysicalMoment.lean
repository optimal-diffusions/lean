import SqrtDiffusion.November.PersistenceSegmentLaw
import SqrtDiffusion.November.PersistenceTransfer
import SqrtDiffusion.Channel.MomentDomination

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Probability
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Quantitative persistence on the original path using the manuscript's
local Gaussian covariance moment, absolute-continuity and clipping estimates.
The comparison measures live on the entire physical segment; t may lie
strictly inside that segment. The nominal regularity loss is charged once. -/
theorem physical_persistence_from_local_moment (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a r t v b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D) (hη : 0 ≤ η)
    (har : a ≤ r) (hrt : r ≤ t) (htv : t ≤ v) (hvb : v ≤ b)
    (G R : E → Measure (VectorPath r v ι))
    [∀ z, IsProbabilityMeasure (G z)] [∀ z, IsProbabilityMeasure (R z)]
    (reg : Set E) (mreg : MeasurableSet reg)
    (L A B k δ₀ ρ δH : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hH : 0 ≤ δH) :
    let hrv := hrt.trans htv
    let hab := (har.trans hrv).trans hvb
    let Fr := fun z ↦ sqrt (covarianceEnergy π₀ r z)
    let Ft := fun y : VectorPath r v ι ↦ sqrt (covarianceEnergy π₀ t (y ⟨t,hrt,htv⟩))
    let low := {z | Fr z ≤ L}
    let high := {y | B < Ft y}
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    (visitStateLaw π₀ hD hm hη har).real (low \ reg) ≤ δ₀ →
    (∀ z ∈ low ∩ reg, Integrable (fun y ↦ (Ft y)^k) (G z) ∧
      (∫ y, (Ft y)^k ∂G z) ≤ A^k) →
    (∀ z ∈ low ∩ reg, (R z).real high ≤ exp 1 * (G z).real high + ρ) →
    (∀ z ∈ low ∩ reg, squaredHellinger (reversePathKernel π₀ hD hm hη hrv z) (R z) ≤ δH) →
    P.real {p |
      let z := reverseSolutionPath π₀ hD hm hη hab p
      sqrt (covarianceEnergy π₀ r (z ⟨r,har,hrv.trans hvb⟩)) ≤ L ∧
                  B < sqrt (covarianceEnergy π₀ t (z ⟨t,har.trans hrt,htv.trans hvb⟩))} ≤
      δ₀ + 2 * (exp 1 * (A/B)^k + ρ) + 2*δH := by
  intro hrv hab Fr Ft low high P hexcl hg hb hh
  have ml : MeasurableSet low := measurableSet_le (measurable_covarianceEnergy π₀ r).sqrt measurable_const
  have mh : MeasurableSet high := measurableSet_lt measurable_const
    (((measurable_covarianceEnergy π₀ t).comp (ContinuousMap.measurable_eval _)).sqrt)
  have mg (z) (hz : z ∈ low ∩ reg) : (G z).real high ≤ (A/B)^k :=
    covariance_tail_of_moment (G z) Ft k A B hk hA hB (fun _ ↦ sqrt_nonneg _) (hg z hz).1 (hg z hz).2
  exact two_time_persistence_transfer P
    (fun p ↦ reverseSolutionPath π₀ hD hm hη hab p ⟨r,har,hrv.trans hvb⟩)
    (fun p ↦ forcingRestriction har hvb (reverseSolutionPath π₀ hD hm hη hab p))
    (measurable_reverseSolutionPath_eval π₀ hD hm hη hab _)
    ((measurable_forcingRestriction har hvb).comp (measurable_reverseSolutionPath π₀ hD hm hη hab))
    (visitStateLaw π₀ hD hm hη har) (reversePathKernel π₀ hD hm hη hrv) (physical_persistence_segment_law π₀ hD hm hη har hrv hvb)
    G R low high reg ml mh mreg δ₀ ((A/B)^k) ρ δH (rpow_nonneg (div_nonneg hA hB.le) _) hρ hH hexcl mg hb hh

end SqrtDiffusion.November
