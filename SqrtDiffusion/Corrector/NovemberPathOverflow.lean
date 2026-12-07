import SqrtDiffusion.Corrector.NovemberOverflowMoment

/-! The section moments give the real overflow of the source path. -/

open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 3000000 in
theorem exactClippingOverflow_of_pathMoments
    {h η R p : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (hR : 0 < R) (hp : 2 ≤ p)
    (G : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure G]
    (b g : ℝ → E → E)
    (hg : Measurable (fun x : Icc 0 h × E => g x.1 x.2))
    (hLocal : IsLocallyBoundedDrift h g)
    (hm : ∀ᵐ t ∂volume.restrict (Icc 0 h), ∀ ht : t ∈ Icc 0 h,
      Integrable (fun w => ‖g t (w ⟨t,ht⟩)‖^p) G ∧
      (∫ w, ‖g t (w ⟨t,ht⟩)‖^p ∂G) ≤ (R/16)^p) :
    Integrable (exactClippingOverflow η R b g) G ∧
      (∫ w, exactClippingOverflow η R b g w ∂G) ≤ (1/η)*h*(R^2*(16:ℝ)^(-p)) := by
  let f := fun (t : Icc 0 h) (w : VectorPath 0 h ι) => g t (w t)
  let r : ℝ → VectorPath 0 h ι → ℝ := fun t w => ‖intervalZero f t w‖
  have hJoint : Measurable (fun z : ℝ × VectorPath 0 h ι => r z.1 z.2) := by
    apply Measurable.norm
    apply measurable_intervalZero
    exact hg.comp (measurable_fst.prodMk
      (continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst)))
  have hMom : ∀ᵐ t ∂volume.restrict (Icc 0 h), Integrable (fun w => r t w ^ p) G ∧
      (∫ w, r t w ^ p ∂G) ≤ (R/16)^p := by
    filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with t ht ht'
    simpa only [r,f,intervalZero,ht',dite_true] using ht ht'
  have hPath (w : VectorPath 0 h ι) : IntegrableOn
      (fun t => (max (r t w-R) 0)^2) (Icc 0 h) := by
    obtain ⟨C,hC,hBd⟩ := hLocal.bound_along_path w
    have htP : Measurable (fun t : ℝ => (t,w)) :=
      measurable_id.prodMk (measurable_const (a := w))
    have hs := hJoint.comp htP
    have htMeas : Measurable (r · w) := hs
    apply Integrable.of_bound (((htMeas.sub_const R).max measurable_const).pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le _ hC
    exact (sub_le_self _ hR.le).trans (by simpa only [r,f,intervalZero,ht,dite_true] using hBd ⟨t,ht⟩)
  have hRn (t : ℝ) (w : VectorPath 0 h ι) : 0 ≤ r t w := norm_nonneg _
  have H := integrated_squaredOverflow_of_moments G hh hR hp
    (Real.rpow_nonneg (by positivity : 0 ≤ R/16) p) r hJoint hRn hPath hMom
  let loss := fun w => ∫ t in Icc 0 h, (max (r t w-R) 0)^2
  have he (w : VectorPath 0 h ι) : exactClippingOverflow η R b g w = (1/η)*loss w := by
    rw [exactClippingOverflow_eq hh η R hR.le]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change (max (‖g t (forcingExtension hh w t)‖-R) 0)^2 = (max (r t w-R) 0)^2
    rw [forcingExtension_of_mem hh w ht]
    simp only [r,f,intervalZero,ht,dite_true]
  rw [show exactClippingOverflow η R b g = fun w => (1/η)*loss w from funext he]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← overflow_scale_sixteen (p := p) hR]
  exact H.2

end SqrtDiffusion.Corrector.November
