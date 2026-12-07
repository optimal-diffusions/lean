import SqrtDiffusion.Posterior.EulerTiltWeightedDifferentiability
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Scalar analytic restrictions of the genuine joint Euler tilt maps. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Entire pointwise likelihoods remain analytic along every holomorphic scalar path. -/
theorem analyticOnNhd_eulerTiltWeight_path (r U : EuclideanSpace ℝ ι)
    {g : ℂ → EulerTiltParameter ι} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) :
    AnalyticOnNhd ℂ (fun z => Complex.exp (eulerTiltExponent (g z).1 (g z).2 r U)) s := by
  apply DifferentiableOn.analyticOnNhd _ hs
  intro z hz
  exact ((hasFDerivAt_eulerTiltWeight (g z) r U).differentiableAt.differentiableWithinAt.comp z
    (hg z hz) (Set.mapsTo_univ _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
  {U : Ω → EuclideanSpace ℝ ι}

/-- The actual partition integral is scalar analytic along every path in its working domain. -/
theorem analyticOnNhd_eulerTiltPartitionIntegral_path (r : EuclideanSpace ℝ ι)
    (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {g : ℂ → EulerTiltParameter ι} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) (hmap : Set.MapsTo g s (eulerTiltWorkingDomain K c)) :
    AnalyticOnNhd ℂ (fun z => eulerTiltPartitionIntegral μ U r (g z)) s :=
  ((differentiableOn_eulerTiltPartitionIntegral r hU hK hc hexp).comp hg hmap).analyticOnNhd hs

/-- The chain rule supplies an actual scalar derivative, not a totalized derivative value alone. -/
theorem hasDerivAt_eulerTiltPartitionIntegral_path (r : EuclideanSpace ℝ ι)
    (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {g : ℂ → EulerTiltParameter ι} {z : ℂ} {g' : EulerTiltParameter ι}
    (hg : HasDerivAt g g' z) (hp : g z ∈ eulerTiltWorkingDomain K c) :
    HasDerivAt (fun w => eulerTiltPartitionIntegral μ U r (g w))
      ((∫ x, eulerTiltWeightFDeriv (g z) r (U x) ∂μ) g') z :=
  (hasFDerivAt_eulerTiltPartitionIntegral r hU hK hc hexp hp).2.comp_hasDerivAt z hg

/-- Pointwise normalized densities are scalar analytic, with nonvanishing derived uniformly. -/
theorem analyticOnNhd_eulerTiltNormalizedDensity_path [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) (hmap : Set.MapsTo g s (eulerTiltWorkingDomain K c)) (x : Ω) :
    AnalyticOnNhd ℂ (fun z => normalizedDensity μ
      (fun y => Complex.exp (eulerTiltExponent (g z).1 (g z).2 r (U y))) x) s := by
  have hZ := analyticOnNhd_eulerTiltPartitionIntegral_path r hU hK hc hexp hs hg hmap
  have hne : ∀ z ∈ s, eulerTiltPartitionIntegral μ U r (g z) ≠ 0 := by
    intro z hz
    exact (eulerTilt_partition_control r hU hK hc (hmap hz).1.le (hmap hz).2.le hexp hmoment).2.2.1
  have h := (analyticOnNhd_eulerTiltWeight_path r (U x) hs hg).mul (hZ.inv hne)
  (convert h using 1; try rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Weighted numerators are scalar analytic; their needed integrability is derived from growth. -/
theorem analyticOnNhd_eulerTiltWeightedIntegral_path [CompleteSpace E]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {V : Ω → E}
    (hV : AEStronglyMeasurable V μ) {K c a : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    {g : ℂ → EulerTiltParameter ι} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) (hmap : Set.MapsTo g s (eulerTiltWorkingDomain K c)) :
    AnalyticOnNhd ℂ (fun z => eulerTiltWeightedIntegral μ U r V (g z)) s := by
  have hN : DifferentiableOn ℂ (eulerTiltWeightedIntegral μ U r V) (eulerTiltWorkingDomain K c) := by
    intro p hp
    exact (hasFDerivAt_eulerTiltWeightedIntegral_of_growth r hU hV hK hc ha hgrowth hexp hp).2.2.differentiableAt.differentiableWithinAt
  exact (hN.comp hg hmap).analyticOnNhd hs

/-- Actual normalized first/second moment consumers admit scalar analytic restrictions. -/
theorem analyticOnNhd_eulerTiltNormalizedMoment_path [CompleteSpace E] [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {V : Ω → E}
    (hV : AEStronglyMeasurable V μ) {K c a : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (ha : 0 ≤ a)
    (hgrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ a * (1 + eulerTiltStatistic r (U x)))
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K)
    {g : ℂ → EulerTiltParameter ι} {s : Set ℂ} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) (hmap : Set.MapsTo g s (eulerTiltWorkingDomain K c)) :
    AnalyticOnNhd ℂ (fun z => eulerTiltNormalizedMoment μ U r V (g z)) s :=
  ((differentiableOn_eulerTiltNormalizedMoment r hU hV hK hc ha hgrowth hexp hmoment).comp hg hmap).analyticOnNhd hs

end SqrtDiffusion.Posterior
