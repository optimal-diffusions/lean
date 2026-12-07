import SqrtDiffusion.Diffusion.ReverseDriftLocalLipschitz
import SqrtDiffusion.Diffusion.DyadicMesh

/-! # Derived time continuity on the original compact drift cylinder -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- A genuine compact-cylinder modulus follows from original prior L2; it is not an input. -/
theorem exists_reverseDrift_time_modulus (hprior : MemLp id 2 prior) (eta a b R : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ d > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ z : EuclideanSpace ℝ ι, ‖z‖ ≤ R →
      |u-v| ≤ d → ‖reverseDrift prior eta u z-reverseDrift prior eta v z‖ ≤ epsilon := by
  have hc : IsCompact ((Icc a b) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨d,hd,hbound⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous (continuous_reverseDrift_joint prior hprior eta).continuousOn)
    epsilon hepsilon
  refine ⟨d,hd,?_⟩
  intro u hu v hv z hz huv
  have hz' : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by simpa using hz
  have hh := hbound (u,z) ⟨hu,hz'⟩ (v,z) ⟨hv,hz'⟩
    (by simpa only [Prod.dist_eq,dist_self,Real.dist_eq] using (max_le huv hd.le))
  simpa only [dist_eq_norm] using hh

/-- Fixed radius and epsilon are chosen before the original mesh index tends to infinity. -/
theorem eventually_reverseDrift_time_modulus (hprior : MemLp id 2 prior) (eta a b R : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ z : EuclideanSpace ℝ ι, ‖z‖ ≤ R →
      |u-v| ≤ dyadicMeshWidth a b n →
      ‖reverseDrift prior eta u z-reverseDrift prior eta v z‖ ≤ epsilon := by
  obtain ⟨d,hd,hbound⟩ := exists_reverseDrift_time_modulus prior hprior eta a b R hepsilon
  filter_upwards [(tendsto_dyadicMeshWidth a b).eventually (gt_mem_nhds hd)] with n hn
  intro u hu v hv z hz huv
  exact hbound u hu v hv z hz (huv.trans hn.le)

end SqrtDiffusion.Diffusion
