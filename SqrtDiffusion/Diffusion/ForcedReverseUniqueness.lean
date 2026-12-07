import SqrtDiffusion.Diffusion.ForcedReverseIntegral

/-! # Uniqueness against every continuous integral solution

The comparison paths need not lie in the construction's truncation ball.
Their own finite sup norms supply the actual common local Lipschitz domain.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem IsForcedReversePath.unique (hprior : MemLp id 2 prior)
    {eta a b : ℝ} {hab : a ≤ b} {x : EuclideanSpace ℝ ι}
    {w z v : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz : IsForcedReversePath prior eta hab x w z)
    (hv : IsForcedReversePath prior eta hab x w v) : z = v := by
  let Y := fun t => forcingExtension hab z t - forcingIncrement hab w t
  let V := fun t => forcingExtension hab v t - forcingIncrement hab w t
  obtain ⟨K,hK⟩ := exists_reverseDrift_uniform_lipschitz prior hprior eta a b (‖z‖+‖v‖)
  have hc : Continuous (fun t => Y t - V t) :=
    ((forcingExtension hab z).continuous.sub (forcingIncrement hab w).continuous).sub
      ((forcingExtension hab v).continuous.sub (forcingIncrement hab w).continuous)
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt (fun r => Y r - V r)
      (forcedDriftIntegrand prior eta hab z t - forcedDriftIntegrand prior eta hab v t) (Ici t) t := by
    intro t ht
    exact hasDerivWithinAt_Ici_of_Icc ht
      ((hz.centered_derivative prior hprior ⟨ht.1,ht.2.le⟩).sub
        (hv.centered_derivative prior hprior ⟨ht.1,ht.2.le⟩))
  have hinit : Y a - V a = 0 := by
    simp only [Y,V,forcingExtension_of_mem hab z ⟨le_rfl,hab⟩,
      forcingExtension_of_mem hab v ⟨le_rfl,hab⟩, hz.initial prior, hv.initial prior, sub_self]
  have hbound : ∀ t ∈ Ico a b,
      ‖forcedDriftIntegrand prior eta hab z t - forcedDriftIntegrand prior eta hab v t‖ ≤
        (K:ℝ)*‖Y t - V t‖ := by
    intro t ht
    have hzB : forcingExtension hab z t ∈ Metric.closedBall 0 (‖z‖+‖v‖) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (forcingExtension_norm_le hab z t).trans (le_add_of_nonneg_right (norm_nonneg v))
    have hvB : forcingExtension hab v t ∈ Metric.closedBall 0 (‖z‖+‖v‖) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (forcingExtension_norm_le hab v t).trans (le_add_of_nonneg_left (norm_nonneg z))
    have h := (lipschitzOnWith_iff_norm_sub_le.mp (hK t ⟨ht.1,ht.2.le⟩)) hzB hvB
    have heq : Y t - V t = forcingExtension hab z t - forcingExtension hab v t := by
      dsimp [Y,V]; abel
    simpa only [forcedDriftIntegrand,heq] using h
  have heq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc.continuousOn hd hinit hbound
  apply ContinuousMap.ext
  intro t
  have h := heq t t.2
  have h' : forcingExtension hab z t = forcingExtension hab v t := by
    dsimp [Y,V] at h
    simpa only [sub_left_inj] using sub_eq_zero.mp h
  simpa only [forcingExtension_of_mem hab z t.2,forcingExtension_of_mem hab v t.2] using h'

end SqrtDiffusion.Diffusion
