import SqrtDiffusion.Diffusion.ReverseDriftRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Derived compact-cylinder bounds and uniform local spatial Lipschitz control -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped NNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Compactness bounds the actual derivative; no Lipschitz certificate is assumed. -/
theorem exists_reverseDriftDerivative_bound (hprior : MemLp id 2 prior)
    (eta a b H : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Icc a b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) H,
      ‖reverseDriftDerivative prior eta u z‖ ≤ K := by
  have hc : IsCompact ((Icc a b) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) H) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hb : BddAbove ((fun p : ℝ × EuclideanSpace ℝ ι =>
      ‖reverseDriftDerivative prior eta p.1 p.2‖) ''
      ((Icc a b) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) H)) :=
    hc.bddAbove_image (continuous_reverseDriftDerivative_joint prior hprior eta).norm.continuousOn
  obtain ⟨K,hK⟩ := hb
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro u hu z hz
  exact (hK ⟨(u,z), ⟨hu,hz⟩, rfl⟩).trans (le_max_left _ _)

/-- One derived constant works for all times in the chosen compact interval. -/
theorem exists_reverseDrift_uniform_lipschitz (hprior : MemLp id 2 prior)
    (eta a b H : ℝ) :
    ∃ K : ℝ≥0, ∀ u ∈ Icc a b,
      LipschitzOnWith K (reverseDrift prior eta u) (Metric.closedBall (0 : EuclideanSpace ℝ ι) H) := by
  obtain ⟨K,hK,hbound⟩ := exists_reverseDriftDerivative_bound prior hprior eta a b H
  refine ⟨⟨K,hK⟩, fun u hu => ?_⟩
  apply (convex_closedBall (0 : EuclideanSpace ℝ ι) H).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := reverseDriftDerivative prior eta u)
  · intro z _
    exact (hasFDerivAt_reverseDrift prior hprior eta u z).hasFDerivWithinAt
  · intro z hz
    exact_mod_cast hbound u hu z hz

 theorem exists_reverseDrift_uniform_norm_sub_bound (hprior : MemLp id 2 prior)
    (eta a b H : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Icc a b,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) H,
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) H,
      ‖reverseDrift prior eta u z - reverseDrift prior eta u w‖ ≤ K*‖z-w‖ := by
  obtain ⟨K,hK⟩ := exists_reverseDrift_uniform_lipschitz prior hprior eta a b H
  exact ⟨K, K.coe_nonneg, fun u hu => (lipschitzOnWith_iff_norm_sub_le.mp (hK u hu))⟩

/-- The actual continuous field is bounded on every compact cylinder. -/
theorem exists_reverseDrift_compact_bound (hprior : MemLp id 2 prior)
    (eta a b H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) H,
      ‖reverseDrift prior eta u z‖ ≤ C := by
  have hc : IsCompact ((Icc a b) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) H) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hb : BddAbove ((fun p : ℝ × EuclideanSpace ℝ ι =>
      ‖reverseDrift prior eta p.1 p.2‖) ''
      ((Icc a b) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) H)) :=
    hc.bddAbove_image (continuous_reverseDrift_joint prior hprior eta).norm.continuousOn
  obtain ⟨C,hC⟩ := hb
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u hu z hz
  exact (hC ⟨(u,z), ⟨hu,hz⟩, rfl⟩).trans (le_max_left _ _)

end SqrtDiffusion.Diffusion
