import SqrtDiffusion.Simulation.DriftForwardSpatial

/-! # The genuine forward Volterra operator on uniformly L1 sections -/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set

/-- The literal time-space integral, with the actual open-time kernel. -/
def driftForwardOperator (d : ℕ) (f : DriftFunction d)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ q : ℝ × EuclideanSpace ℝ (Fin d), r q.1 q.2 * driftForwardKernel d f t q.1 q.2 y
    ∂(volume.prod volume)

/-- Actual full three-variable integrability precedes every operator section or
Fubini identity. Only the original positive source-time sections need be L1. -/
theorem integrable_driftForward_triple_bound (d : ℕ) (f : DriftFunction d)
    {H t β M : ℝ} (ht : 0 < t) (htH : t ≤ H) (hβ : 0 ≤ β) (_hM : 0 ≤ M)
    (hf : Measurable (fun q : Icc (0:ℝ) H × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ u ∈ Icc (0:ℝ) H, ∀ z : EuclideanSpace ℝ (Fin d), ‖f u z‖ ≤ β)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : AEStronglyMeasurable (Function.uncurry r) (volume.prod volume))
    (hrL1 : ∀ u ∈ Ioc (0:ℝ) H, Integrable (r u) volume)
    (hr_bound : ∀ u ∈ Ioc (0:ℝ) H, (∫ z, |r u z|) ≤ M) :
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      r q.1 q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) ∧
    (∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      |r q.1 q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2|
      ∂(volume.prod (volume.prod volume))) ≤ M*β*Real.sqrt (2*t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := fun q : ℝ × (E × E) => r q.1 q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2
  have hK : Measurable (fun q : ℝ × (E × E) => driftForwardKernel d f t q.1 q.2.1 q.2.2) :=
    (measurable_driftForwardKernel_restricted d f H hf).comp
      ((measurable_const : Measurable (fun _ : ℝ × (E × E) =>
        (⟨t,ht.le,htH⟩ : Icc (0:ℝ) H))).prodMk measurable_id)
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure E)
  have hrF : AEStronglyMeasurable (fun q : ℝ × (E × E) => r q.1 q.2.1)
      (volume.prod (volume.prod volume)) :=
    hr.comp_fst.comp_measurePreserving (hassoc.symm MeasurableEquiv.prodAssoc)
  have hF : AEStronglyMeasurable F (volume.prod (volume.prod volume)) :=
    hrF.mul hK.aestronglyMeasurable
  have hsection (u : ℝ) : Integrable (fun q : E × E => F (u,q)) (volume.prod volume) ∧
      (∫ q : E × E, ‖F (u,q)‖ ∂(volume.prod volume)) ≤ M*β*forwardHeatTimeWeight t u := by
    by_cases hu : u ∈ Ioo (0:ℝ) t
    · have huH : u ∈ Ioc (0:ℝ) H := ⟨hu.1,hu.2.le.trans htH⟩
      have hs := integrable_driftForward_spatial_bound d f ⟨ht.le,htH⟩ hf hf_bound u (r u) (hrL1 u huH)
      refine ⟨hs.1,?_⟩
      calc
        _ ≤ (∫ z, |r u z|) * (β*forwardHeatTimeWeight t u) := by
          simpa only [F,Real.norm_eq_abs] using hs.2
        _ ≤ M * (β*forwardHeatTimeWeight t u) :=
          mul_le_mul_of_nonneg_right (hr_bound u huH)
            (mul_nonneg hβ (forwardHeatTimeWeight_nonneg t u))
        _ = _ := by ring
    · have he : (fun q : E × E => F (u,q)) = 0 := by
        funext q
        simp only [F,driftForwardKernel,ite_eq_right hu,mul_zero,Pi.zero_apply]
      refine ⟨by rw [he]; exact integrable_zero _ _ _,?_⟩
      have hz (q : E × E) : F (u,q) = 0 := congrFun he q
      simp only [hz,norm_zero,integral_zero,forwardHeatTimeWeight,indicator_of_notMem hu,mul_zero,le_refl]
  have htime : Integrable (fun u => ∫ q : E × E, ‖F (u,q)‖ ∂(volume.prod volume)) volume := by
    refine ((integrable_forwardHeatTimeWeight ht).1.const_mul (M*β)).mono'
      hF.norm.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    exact (hsection u).2
  have hi : Integrable F (volume.prod (volume.prod volume)) :=
    (integrable_prod_iff hF).2 ⟨Filter.Eventually.of_forall fun u => (hsection u).1,htime⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫ u, ∫ q : E × E, ‖F (u,q)‖ ∂(volume.prod volume) := by
      simpa only [Real.norm_eq_abs] using integral_prod (fun q => ‖F q‖) hi.norm
    _ ≤ ∫ u, M*β*forwardHeatTimeWeight t u :=
      integral_mono htime ((integrable_forwardHeatTimeWeight ht).1.const_mul _) (fun u => (hsection u).2)
    _ = _ := by rw [integral_const_mul,(integrable_forwardHeatTimeWeight ht).2]

/-- The actual time-space operator has genuine a.e. source sections and an L1
endpoint output, with the original dimension-free constant. -/
theorem integrable_driftForwardOperator_bound (d : ℕ) (f : DriftFunction d)
    {H t β M : ℝ} (ht : 0 < t) (htH : t ≤ H) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hf : Measurable (fun q : Icc (0:ℝ) H × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ u ∈ Icc (0:ℝ) H, ∀ z : EuclideanSpace ℝ (Fin d), ‖f u z‖ ≤ β)
    (r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : AEStronglyMeasurable (Function.uncurry r) (volume.prod volume))
    (hrL1 : ∀ u ∈ Ioc (0:ℝ) H, Integrable (r u) volume)
    (hr_bound : ∀ u ∈ Ioc (0:ℝ) H, (∫ z, |r u z|) ≤ M) :
    (∀ᵐ y ∂volume, Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      r q.1 q.2 * driftForwardKernel d f t q.1 q.2 y) (volume.prod volume)) ∧
    Integrable (driftForwardOperator d f r t) volume ∧
    (∫ y, |driftForwardOperator d f r t y|) ≤ M*β*Real.sqrt (2*t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := fun q : ℝ × (E × E) => r q.1 q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2
  let G := fun q : (ℝ × E) × E => r q.1.1 q.1.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2
  have hfull := integrable_driftForward_triple_bound d f ht htH hβ hM hf hf_bound r hr hrL1 hr_bound
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure E)
  have hG : Integrable G ((volume.prod volume).prod volume) :=
    hassoc.integrable_comp_of_integrable hfull.1
  have houtput : Integrable (driftForwardOperator d f r t) volume := hG.integral_prod_right
  have hnorm : Integrable (fun y => ∫ q : ℝ × E, |G (q,y)| ∂(volume.prod volume)) volume := by
    simpa only [Real.norm_eq_abs] using hG.integral_norm_prod_right
  refine ⟨hG.prod_left_ae,houtput,?_⟩
  calc
    _ ≤ ∫ y, ∫ q : ℝ × E, |G (q,y)| ∂(volume.prod volume) := by
      refine integral_mono houtput.abs hnorm (fun y => ?_)
      simpa only [driftForwardOperator,G,Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun q : ℝ × E => G (q,y))
    _ = ∫ q : (ℝ × E) × E, |G q| ∂((volume.prod volume).prod volume) :=
      (integral_prod_symm _ hG.abs).symm
    _ = ∫ q : ℝ × (E × E), |F q| ∂(volume.prod (volume.prod volume)) :=
      hassoc.integral_comp' (fun q => |F q|)
    _ ≤ _ := hfull.2

end SqrtDiffusion.Simulation
