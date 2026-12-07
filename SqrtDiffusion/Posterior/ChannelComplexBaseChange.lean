import SqrtDiffusion.Posterior.ComplexChannelRebaseExponent
import SqrtDiffusion.Posterior.NormalizedMeasureRebase
import SqrtDiffusion.Posterior.ChannelComplexPhysicalMean
import SqrtDiffusion.Posterior.ChannelComplexTiltRecentering

/-! Exact change of starting posterior for the actual complex channel mean.
No identity theorem, smaller radius, or second-start moment assumption is used. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Euler-relative coordinates of a fixed complex physical point. -/
def channelComplexPointParameter (s : ℝ) (z : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) : EulerTiltParameter ι :=
  (τ,X-realEuclideanComplexification z-
    (Complex.exp τ-1) • realEuclideanComplexification (Channel.posteriorMean prior s z))

/-- The genuine positive same-time posterior base-change density. -/
def channelSpatialBaseDensity (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → ℝ :=
  realEulerSpatialDensity (Channel.posterior prior s z0)
    (Channel.posteriorFluctuation prior s z0) (z1-z0)

theorem measurable_channelSpatialBaseDensity (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι) :
    Measurable (channelSpatialBaseDensity prior s z0 z1) :=
  measurable_realEulerSpatialDensity (z1-z0) (measurable_posteriorFluctuation (prior := prior) s z0)

theorem channelSpatialBaseDensity_pos (s : ℝ) (z0 z1 y : EuclideanSpace ℝ ι) :
    0<channelSpatialBaseDensity prior s z0 z1 y := by
  have hz := channelEuler_partition_pos prior s 0 z0 (z1-z0)
  simp only [channelEulerTiltExponent_zero_eq_inner] at hz
  exact div_pos (Real.exp_pos _) hz

theorem posterior_eq_channelSpatialBaseDensity (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι) :
    Channel.posterior prior s z1 =
      positiveWeightMeasure (Channel.posterior prior s z0) (channelSpatialBaseDensity prior s z0 z1) := by
  have h := posterior_spatial_eq_realEulerMeasure prior s z0 (z1-z0)
  have he : z0+(z1-z0)=z1 := by abel
  rw [he] at h
  exact h

/-- A nonzero constant and the genuine positive base-change density factor the raw weights. -/
theorem channelComplexPoint_raw_rebase (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) :
    ∃ c : ℂ, c≠0 ∧ ∀ y,
      Complex.exp (channelComplexTiltExponent prior s z0 (channelComplexPointParameter prior s z0 τ X) y) =
      c*((channelSpatialBaseDensity prior s z0 z1 y:ℂ)*
        Complex.exp (channelComplexTiltExponent prior s z1 (channelComplexPointParameter prior s z1 τ X) y)) := by
  let Z := ∫ y,Real.exp (channelEulerTiltExponent prior s 0 z0 (z1-z0) y) ∂Channel.posterior prior s z0
  have hZ : 0<Z := channelEuler_partition_pos prior s 0 z0 (z1-z0)
  have hZc : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  refine ⟨Complex.exp (channelComplexRebaseConstant prior s z0 z1 τ X)*(Z:ℂ),
    mul_ne_zero (Complex.exp_ne_zero _) hZc,?_⟩
  intro y
  dsimp only [channelComplexPointParameter]
  rw [exp_channelComplexTiltExponent_rebase]
  have hr : channelSpatialBaseDensity prior s z0 z1 y =
      Real.exp (channelEulerTiltExponent prior s 0 z0 (z1-z0) y)/Z := by
    simp only [channelSpatialBaseDensity,realEulerSpatialDensity,Z,
      channelEulerTiltExponent_zero_eq_inner]
  rw [hr,Complex.ofReal_div]
  field_simp

/-- Exact density transport, relative to the two different actual posterior bases. -/
theorem channelComplexPoint_density_rebase (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltDensity prior s z0 (channelComplexPointParameter prior s z0 τ X) y =
      (channelSpatialBaseDensity prior s z0 z1 y:ℂ)*
        channelComplexTiltDensity prior s z1 (channelComplexPointParameter prior s z1 τ X) y := by
  obtain ⟨c,hc,hraw⟩ := channelComplexPoint_raw_rebase prior s z0 z1 τ X
  have ht := normalizedDensity_positiveWeight_rebase (Channel.posterior prior s z0)
    (channelSpatialBaseDensity prior s z0 z1) (measurable_channelSpatialBaseDensity prior s z0 z1)
    (fun y => (channelSpatialBaseDensity_pos prior s z0 z1 y).le) _ _ c hc hraw y
  rw [←posterior_eq_channelSpatialBaseDensity] at ht
  exact ht

/-- Genuine first-reference normalization and physical moments transfer to the second chart. -/
theorem channelComplexPoint_rebase_control (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι)
    (hZ0 : channelComplexTiltPartition prior s z0 (channelComplexPointParameter prior s z0 τ X)≠0)
    (hraw0 : Integrable (fun y => Complex.exp (channelComplexTiltExponent prior s z0
      (channelComplexPointParameter prior s z0 τ X) y)) (Channel.posterior prior s z0))
    (hY0 : Integrable (fun y => channelComplexTiltDensity prior s z0
      (channelComplexPointParameter prior s z0 τ X) y • realEuclideanComplexification (Real.exp s • y))
      (Channel.posterior prior s z0)) :
    channelComplexTiltPartition prior s z1 (channelComplexPointParameter prior s z1 τ X)≠0 ∧
    Integrable (fun y => Complex.exp (channelComplexTiltExponent prior s z1
      (channelComplexPointParameter prior s z1 τ X) y)) (Channel.posterior prior s z1) ∧
    Integrable (fun y => channelComplexTiltDensity prior s z1
      (channelComplexPointParameter prior s z1 τ X) y • realEuclideanComplexification (Real.exp s • y))
      (Channel.posterior prior s z1) := by
  obtain ⟨c,hc,hraw⟩ := channelComplexPoint_raw_rebase prior s z0 z1 τ X
  have hr := measurable_channelSpatialBaseDensity prior s z0 z1
  have hp := fun y => (channelSpatialBaseDensity_pos prior s z0 z1 y).le
  have hz := partition_positiveWeight_rebase_ne_zero (Channel.posterior prior s z0) _ hr hp _ _ c hraw hZ0
  have hi := integrable_positiveWeight_rebase (Channel.posterior prior s z0) _ hr hp _ _ c hc hraw hraw0
  have hy := integrable_normalized_positiveWeight_rebase (Channel.posterior prior s z0) _ hr hp _ _ c hc hraw
    (fun y => realEuclideanComplexification (Real.exp s • y)) hY0
  rw [←posterior_eq_channelSpatialBaseDensity] at hz hi hy
  exact ⟨hz,hi,hy⟩

/-- The actual normalized complex channel mean is independent of the starting chart,
provided its first-chart integrals are genuine and its raw partition is nonzero. -/
theorem channelComplexTiltMean_rebase (s : ℝ) (z0 z1 : EuclideanSpace ℝ ι)
    (τ : ℂ) (X : EuclideanSpace ℂ ι)
    (hZ0 : channelComplexTiltPartition prior s z0 (channelComplexPointParameter prior s z0 τ X)≠0)
    (hraw0 : Integrable (fun y => Complex.exp (channelComplexTiltExponent prior s z0
      (channelComplexPointParameter prior s z0 τ X) y)) (Channel.posterior prior s z0))
    (hY0 : Integrable (fun y => channelComplexTiltDensity prior s z0
      (channelComplexPointParameter prior s z0 τ X) y • realEuclideanComplexification (Real.exp s • y))
      (Channel.posterior prior s z0)) :
    channelComplexTiltMean prior s z0 (channelComplexPointParameter prior s z0 τ X) =
      channelComplexTiltMean prior s z1 (channelComplexPointParameter prior s z1 τ X) := by
  obtain ⟨hz1,hi1,hy1⟩ := channelComplexPoint_rebase_control prior s z0 z1 τ X hZ0 hraw0 hY0
  rw [channelComplexTiltMean_eq_physical_integral prior s z0 _
    (integrable_normalizedDensity hraw0) (integral_normalizedDensity hZ0) hY0,
    channelComplexTiltMean_eq_physical_integral prior s z1 _
      (integrable_normalizedDensity hi1) (integral_normalizedDensity hz1) hy1]
  congr 1
  obtain ⟨c,hc,hraw⟩ := channelComplexPoint_raw_rebase prior s z0 z1 τ X
  have he := normalized_integral_positiveWeight_rebase (Channel.posterior prior s z0)
    _ (measurable_channelSpatialBaseDensity prior s z0 z1)
    (fun y => (channelSpatialBaseDensity_pos prior s z0 z1 y).le) _ _ c hc hraw
    (fun y => realEuclideanComplexification (Real.exp s • y))
  rw [←posterior_eq_channelSpatialBaseDensity] at he
  exact he

end SqrtDiffusion.Posterior
