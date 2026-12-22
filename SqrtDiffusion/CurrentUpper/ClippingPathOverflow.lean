import SqrtDiffusion.CurrentUpper.ClippingIntegratedSquare

/-! Relative Borel measurability and genuine local boundedness supply all
pathwise overflow integrability; only actual marginal drift moments remain. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Corrector.November
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {h : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def clippingPathNorm (g : ℝ → E → E) (t : ℝ) (w : VectorPath 0 h ι) : ℝ :=
  ‖intervalZero (fun (u : Icc (0:ℝ) h) (path : VectorPath 0 h ι) => g u (path u)) t w‖

theorem measurable_clippingPathNorm (g : ℝ → E → E)
    (hg : Measurable (fun p : Icc (0:ℝ) h × E => g p.1 p.2)) :
    Measurable (Function.uncurry (clippingPathNorm (h:=h) g)) := by
  apply Measurable.norm
  apply measurable_intervalZero
  have hev : Measurable (fun p : Icc (0:ℝ) h × VectorPath 0 h ι => p.2 p.1):=
    continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst)
  exact hg.comp (measurable_fst.prodMk hev)

theorem clippingPathNorm_nonneg (g : ℝ → E → E) (t : ℝ) (w : VectorPath 0 h ι) :
    0≤clippingPathNorm g t w:=norm_nonneg _

theorem scalar_fourth_overflow_integrable {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (r : ℝ → ℝ) (hr : Measurable r) (hb : ∀ t∈Icc (0:ℝ) h,r t≤C) :
    IntegrableOn (fun t => (max (r t-R) 0)^4) (Icc (0:ℝ) h) := by
  have hm : Measurable (fun t => (max (r t-R) 0)^4):=
    ((hr.sub_const R).max measurable_const).pow_const 4
  apply Integrable.of_bound (μ:=volume.restrict (Icc (0:ℝ) h)) hm.aestronglyMeasurable (C^4)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_of_nonneg (by positivity : 0≤(max (r t-R) 0)^4)]
  have hmax : max (r t-R) 0≤C:=max_le (by linarith only [hb t ht,hR]) hC
  exact pow_le_pow_left₀ (le_max_right (r t-R) 0) hmax 4

theorem clippingPathNorm_fourth_integrable {R : ℝ} (hR : 0≤R) (g : ℝ → E → E)
    (hg : Measurable (fun p : Icc (0:ℝ) h × E => g p.1 p.2))
    (hLocal : IsLocallyBoundedDrift h g) (w : VectorPath 0 h ι) :
    IntegrableOn (fun t => (max (clippingPathNorm g t w-R) 0)^4) (Icc (0:ℝ) h) := by
  obtain ⟨C,hC,hbound⟩:=hLocal.bound_along_path w
  have hpair : Measurable (fun t : ℝ => (t,w)):=measurable_id.prodMk measurable_const
  have hraw:=(measurable_clippingPathNorm g hg).comp hpair
  have hm : Measurable (fun t => clippingPathNorm g t w):=by
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using hraw
  apply scalar_fourth_overflow_integrable hR hC (clippingPathNorm g · w) hm
  intro t ht
  unfold clippingPathNorm intervalZero
  rw [dite_eq_left ht]
  exact hbound ⟨t,ht⟩

set_option maxHeartbeats 1800000 in
theorem clipping_path_overflow_secondMoment
    (μ : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure μ]
    {R p : ℝ} (hh : 0≤h) (hR : 0<R) (hp : 4≤p) (g : ℝ → E → E)
    (hg : Measurable (fun q : Icc (0:ℝ) h × E => g q.1 q.2))
    (hLocal : IsLocallyBoundedDrift h g)
    (hMom : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) h),
      MemLp (clippingPathNorm g t) (ENNReal.ofReal p) μ ∧
        lpNorm (clippingPathNorm g t) (ENNReal.ofReal p) μ≤R/16) :
    let loss:=fun w => ∫ t in Icc (0:ℝ) h,(max (clippingPathNorm g t w-R) 0)^2
    MemLp loss 2 μ ∧ (∫ w,(loss w)^2 ∂μ)≤h^2*R^4*(16:ℝ)^(-p) := by
  intro loss
  have hMom' : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) h),
      Integrable (fun w => clippingPathNorm g t w^p) μ ∧
        (∫ w,clippingPathNorm g t w^p ∂μ)≤(R/16)^p := by
    filter_upwards [hMom] with t ht
    have H:=moment_of_lpNorm_le μ (by linarith only [hp] : 0<p) _ ht.1 ht.2
    simpa only [Real.norm_eq_abs,abs_of_nonneg (clippingPathNorm_nonneg _ _ _)] using H
  have H:=integrated_squaredOverflow_secondMoment μ hh hR hp (Real.rpow_nonneg (by positivity) _)
    (clippingPathNorm g) (measurable_clippingPathNorm g hg) (clippingPathNorm_nonneg g)
    (clippingPathNorm_fourth_integrable hR.le g hg hLocal) hMom'
  refine ⟨H.1,H.2.trans_eq ?_⟩
  rw [fourthOverflow_scale_sixteen hR]
  ring

end SqrtDiffusion.CurrentUpper
