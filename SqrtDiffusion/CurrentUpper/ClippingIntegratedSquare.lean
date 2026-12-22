import SqrtDiffusion.CurrentUpper.ClippingIntegratedFourth

/-! The actual time-integrated squared overflow has a genuine second moment.
No undefined time or probability integral can satisfy the estimate vacuously. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Diffusion
open scoped ENNReal

theorem squaredOverflow_integral_square {h R : ℝ} (hh : 0≤h)
    (r : ℝ → ℝ) (hr : Measurable r)
    (hi : IntegrableOn (fun t => (max (r t-R) 0)^4) (Icc (0:ℝ) h)) :
    (∫ t in Icc (0:ℝ) h,(max (r t-R) 0)^2)^2≤
      h*(∫ t in Icc (0:ℝ) h,(max (r t-R) 0)^4) := by
  let ν:=volume.restrict (Icc (0:ℝ) h)
  let f:=fun t => (max (r t-R) 0)^2
  have hm : Measurable f:=((hr.sub_const R).max measurable_const).pow_const 2
  have hf : MemLp f 2 ν := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have heq : (fun t => (f t)^2)=(fun t => (max (r t-R) 0)^4) := by
      funext t
      dsimp only [f]
      ring
    rw [heq]
    exact hi
  have H:=integral_mul_le_sqrt_of_memLp_two hf (memLp_const (1:ℝ) : MemLp (fun _ : ℝ => (1:ℝ)) 2 ν)
    (fun t => sq_nonneg _) (fun _ => zero_le_one)
  have he : (∫ t,(f t)^2 ∂ν)=∫ t in Icc (0:ℝ) h,(max (r t-R) 0)^4 := by
    apply integral_congr_ae
    exact .of_forall fun t => by dsimp only [f]; ring
  simp only [mul_one,one_pow,integral_const,smul_eq_mul,ν,measureReal_restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_real_Icc,sub_zero,max_eq_left hh] at H
  rw [he] at H
  have hsq:=pow_le_pow_left₀ (integral_nonneg fun t => sq_nonneg _) H 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun t => by positivity),Real.sq_sqrt hh] at hsq
  nlinarith only [hsq]

set_option maxHeartbeats 1800000 in
theorem integrated_squaredOverflow_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h R p M : ℝ} (hh : 0≤h) (hR : 0<R) (hp : 4≤p) (hM : 0≤M)
    (r : ℝ → Ω → ℝ) (hm : Measurable (Function.uncurry r)) (hr : ∀ t w,0≤r t w)
    (hPath : ∀ w,IntegrableOn (fun t => (max (r t w-R) 0)^4) (Icc (0:ℝ) h))
    (hMom : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) h),
      Integrable (fun w => r t w^p) μ ∧ (∫ w,r t w^p ∂μ)≤M) :
    let loss:=fun w => ∫ t in Icc (0:ℝ) h,(max (r t w-R) 0)^2
    MemLp loss 2 μ ∧ (∫ w,(loss w)^2 ∂μ)≤h^2*(M/R^(p-4)) := by
  intro loss
  let fourth:=fun w => ∫ t in Icc (0:ℝ) h,(max (r t w-R) 0)^4
  have hfourth:=integrated_fourthOverflow_of_moments μ hh hR hp hM r hm hr hPath hMom
  have hmeas : Measurable loss:=
    (((hm.sub_const R).max measurable_const).pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  have hpt (w : Ω) : (loss w)^2≤h*fourth w:=
    squaredOverflow_integral_square hh (r · w) (hm.comp (measurable_id.prodMk measurable_const)) (hPath w)
  have hiUpper : Integrable (fun w => h*fourth w) μ:=hfourth.1.const_mul h
  have hi : Integrable (fun w => (loss w)^2) μ:=hiUpper.mono' (hmeas.pow_const 2).aestronglyMeasurable
    (.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w)
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hi,?_⟩
  calc
    _≤∫ w,h*fourth w ∂μ:=integral_mono hi hiUpper hpt
    _≤h*(h*(M/R^(p-4))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hfourth.2 hh
    _=h^2*(M/R^(p-4)):=by ring

end SqrtDiffusion.CurrentUpper
