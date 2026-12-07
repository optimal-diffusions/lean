import SqrtDiffusion.Simulation.DriftForwardKernel

/-! # Genuine weighted spatial sections of the original forward kernel -/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set

/-- A genuine L1 source section may have either sign. Its actual two-space
integrand is integrable before Fubini is used, including zero/outside time gaps. -/
theorem integrable_driftForward_spatial_bound (d : ℕ) (f : DriftFunction d)
    {H t β : ℝ} (ht : t ∈ Icc (0:ℝ) H)
    (hf : Measurable (fun q : Icc (0:ℝ) H × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ u ∈ Icc (0:ℝ) H, ∀ z : EuclideanSpace ℝ (Fin d), ‖f u z‖ ≤ β)
    (u : ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ) (hr : Integrable r volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      r q.1 * driftForwardKernel d f t u q.1 q.2) (volume.prod volume) ∧
    (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |r q.1 * driftForwardKernel d f t u q.1 q.2| ∂(volume.prod volume)) ≤
      (∫ z, |r z|) * (β*forwardHeatTimeWeight t u) := by
  let F := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    r q.1 * driftForwardKernel d f t u q.1 q.2
  have hK : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      driftForwardKernel d f t u q.1 q.2) :=
    (measurable_driftForwardKernel_restricted d f H hf).comp
      ((measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (⟨t,ht⟩ : Icc (0:ℝ) H))).prodMk
        (measurable_const.prodMk measurable_id))
  have hF : AEStronglyMeasurable F (volume.prod volume) :=
    hr.aestronglyMeasurable.comp_fst.mul hK.aestronglyMeasurable
  have hsection (z : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y => F (z,y)) volume :=
    (integrable_driftForwardKernel_bound d f ht.2 hf_bound u z).1.const_mul (r z)
  have hbound (z : EuclideanSpace ℝ (Fin d)) :
      (∫ y, ‖F (z,y)‖) ≤ |r z| * (β*forwardHeatTimeWeight t u) := by
    simp only [F,Real.norm_eq_abs,abs_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integrable_driftForwardKernel_bound d f ht.2 hf_bound u z).2 (abs_nonneg _)
  have hnorm : Integrable (fun z => ∫ y, ‖F (z,y)‖) volume := by
    refine (hr.abs.mul_const (β*forwardHeatTimeWeight t u)).mono'
      hF.norm.integral_prod_right' (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact hbound z
  have hi : Integrable F (volume.prod volume) :=
    (integrable_prod_iff hF).2 ⟨Filter.Eventually.of_forall hsection,hnorm⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫ z, ∫ y, ‖F (z,y)‖ := by
      simpa only [Real.norm_eq_abs] using integral_prod (fun q => ‖F q‖) hi.norm
    _ ≤ ∫ z, |r z| * (β*forwardHeatTimeWeight t u) :=
      integral_mono hnorm (hr.abs.mul_const _) hbound
    _ = _ := integral_mul_const _ _

end SqrtDiffusion.Simulation
