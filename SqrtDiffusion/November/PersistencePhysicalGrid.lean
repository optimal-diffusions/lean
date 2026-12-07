import SqrtDiffusion.November.PersistencePhysicalMoment
import SqrtDiffusion.November.PhysicalStepOccupation
import SqrtDiffusion.November.PersistenceObservable
open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Probability SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The local analytic inputs on the segment [r,v]. The covariance moment
refers to the Gaussian reference path and the Hellinger loss to the
constructed exact reverse path kernel started at the specified z. -/
structure PersistenceLocalBounds (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η r t v : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D) (hη : 0 ≤ η)
    (hrt : r ≤ t) (htv : t ≤ v) (L C k δ₀ ρ δH : ℝ) (startLaw : Measure E) where
  gaussian : E → Measure (VectorPath r v ι)
  clipped : E → Measure (VectorPath r v ι)
  gaussian_prob : ∀ z, IsProbabilityMeasure (gaussian z)
  clipped_prob : ∀ z, IsProbabilityMeasure (clipped z)
  regular : Set E
  regular_measurable : MeasurableSet regular
  exclusion : startLaw.real ({z | sqrt (covarianceEnergy π₀ r z) ≤ L} \ regular) ≤ δ₀
  moment : ∀ z ∈ {z | sqrt (covarianceEnergy π₀ r z) ≤ L} ∩ regular,
    let f := fun w : VectorPath r v ι ↦ sqrt (covarianceEnergy π₀ t (w ⟨t,hrt,htv⟩))
    Integrable (fun w ↦ (f w)^k) (gaussian z) ∧ (∫ w, (f w)^k ∂gaussian z) ≤ (C*L)^k
  bounded_loss : ∀ z ∈ {z | sqrt (covarianceEnergy π₀ r z) ≤ L} ∩ regular,
    let high := {w : VectorPath r v ι | 2*C*L < sqrt (covarianceEnergy π₀ t (w ⟨t,hrt,htv⟩))}
    (clipped z).real high ≤ exp 1 * (gaussian z).real high + ρ
  hellinger : ∀ z ∈ {z | sqrt (covarianceEnergy π₀ r z) ≤ L} ∩ regular,
    squaredHellinger (reversePathKernel π₀ hD hm hη (hrt.trans htv) z) (clipped z) ≤ δH

/-- Connect deterministic absolute-time rows to the exact persistence
predicate used by the bisection-count theorem, including the whole-step
horizon restriction on the Gaussian and clipped laws. -/
theorem visit_two_time_of_local_bounds (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D) (hη : 0 ≤ η)
    (hab : a ≤ b) {hf hc σ C k δ₀ ρ δH : ℝ}
    (hhc : 0 < hc) (hσ : 0 < σ) (hC : 0 < C) (hk : 0 < k) (hρ : 0 ≤ ρ) (hH : 0 ≤ δH)
    (rows : ∀ r t L, 4*σ/hc ≤ L → L ≤ 4*σ/hf → (har : a ≤ r) → (hrt : r < t) →
      (htv : t ≤ r+4*σ/L) → r+4*σ/L ≤ b →
      Nonempty (PersistenceLocalBounds π₀ hD hm hη hrt.le htv L C k δ₀ ρ δH (visitStateLaw π₀ hD hm hη har))) :
    TwoTimePersistence ((outputLaw π₀ a).prod (vectorPathLaw hab ι))
      (visitCovariance π₀ hD hm hη hab) a b hf hc σ (2*C) (δ₀+2*(exp 1*(1/2:ℝ)^k+ρ)+2*δH) := by
  intro r t L low high har hrt htv hvb
  obtain ⟨row⟩ := rows r t L low high har hrt htv hvb
  let _ := row.gaussian_prob
  let _ := row.clipped_prob
  have hL : 0 < L := lt_of_lt_of_le (div_pos (by positivity) hhc) low
  have out := physical_persistence_from_local_moment π₀ hD hm hη har hrt.le htv hvb row.gaussian row.clipped
    row.regular row.regular_measurable L (C*L) (2*C*L) k δ₀ ρ δH (by positivity) (by positivity)
    hk hρ hH row.exclusion row.moment row.bounded_loss row.hellinger
  have ratio : C*L/(2*C*L)=(1/2:ℝ) := by field_simp
  simpa only [visitCovariance,forcingExtension_of_mem hab _ (show r ∈ Icc a b from ⟨har,hrt.le.trans (htv.trans hvb)⟩),
    forcingExtension_of_mem hab _ (show t ∈ Icc a b from ⟨har.trans hrt.le,htv.trans hvb⟩), ratio] using out

end SqrtDiffusion.November
