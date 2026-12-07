import SqrtDiffusion.Algorithm.NovemberFORSSourceSchedule
import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood

/-! CCDR Appendix F.4: closing the apparently circular change of measure.
The envelope only has to be finite almost everywhere; its integrability is
deduced, not assumed. The calibration is on variance ratio, not absolute
step size. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

theorem exp_clip_excess_le (a B k ell : ℝ) (_hb : 0≤B) (_hk : 0≤k) (hℓ : k≤ell) :
    Real.exp (k*max (|a|-B) 0) - 1 ≤ Real.exp (-ell*B)*Real.exp (ell*|a|) := by
  rw [←Real.exp_add]
  by_cases h : |a|≤B
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,Real.exp_zero,sub_self]
    exact Real.exp_nonneg _
  · have h' := le_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr h')]
    have hle := mul_le_mul_of_nonneg_right hℓ (sub_nonneg.mpr h')
    have hE := Real.exp_le_exp.mpr hle
    rw [show -ell*B+ell*|a|=ell*(|a|-B) by ring]
    linarith only [hE]

theorem clip_bootstrap_point {e m : ℝ} (_he : 0 ≤ e) (hm : 0 ≤ m) (h : e^2 ≤ (1+e)*m) :
    e ≤ m + Real.sqrt m := by
  by_cases hle : e ≤ m
  · linarith only [hle,Real.sqrt_nonneg m]
  · have hp : 0≤e-m := by linarith only [le_of_not_ge hle]
    have hm' := mul_nonneg hm hp
    have hs : (e-m)^2 ≤ (Real.sqrt m)^2 := by nlinarith only [h,hm',Real.sq_sqrt hm]
    have hb := (abs_le_of_sq_le_sq' hs (Real.sqrt_nonneg _)).2
    linarith only [hb]

/-- Averaged F.3 self-improvement, including integrability. The inequality
with e on both sides is what density transport actually proves. -/
theorem clip_bootstrap_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (e m : Ω → ℝ)
    (hme : Measurable e) (hmm : Measurable m) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x) (hi : Integrable m μ)
    (hpoint : ∀ᵐ x ∂μ, (e x)^2 ≤ (1+e x)*m x) :
    Integrable e μ ∧ (∫ x, e x ∂μ) ≤ (∫ x, m x ∂μ) + Real.sqrt (∫ x, m x ∂μ) := by
  let s := fun x => Real.sqrt (m x)
  have hs0 (x : Ω) : 0 ≤ s x := Real.sqrt_nonneg _
  have hsq : ∀ᵐ x ∂μ, (s x)^2 = m x := hm.mono (fun x hx => Real.sq_sqrt hx)
  have hsi : Integrable s μ := ((integrable_const (1:ℝ)).add hi).mono' hmm.sqrt.aestronglyMeasurable (by
    filter_upwards [hsq] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hs0 x)]
    change s x ≤ 1+m x
    nlinarith only [sq_nonneg (s x-1),hx])
  have hsi2 : Integrable (fun x => (s x)^2) μ := hi.congr (hsq.mono fun _ h => h.symm)
  have hJ := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (f:=s)
    (continuous_pow 2).continuousOn isClosed_Ici (.of_forall hs0) hsi hsi2
  change (∫ x,s x ∂μ)^2 ≤ ∫ x,(s x)^2 ∂μ at hJ
  rw [integral_congr_ae hsq] at hJ
  have hsA : (∫ x, s x ∂μ) ≤ Real.sqrt (∫ x,m x ∂μ) := Real.le_sqrt_of_sq_le hJ
  have hau : ∀ᵐ x ∂μ, e x ≤ m x+s x := by
    filter_upwards [he,hm,hpoint] with x hx hy hz
    exact clip_bootstrap_point hx hy hz
  have heI : Integrable e μ := (hi.add hsi).mono' hme.aestronglyMeasurable (by
    filter_upwards [he,hau] with x hx hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx,Pi.add_apply] using hy)
  have hab := integral_mono_ae heI (hi.add hsi) hau
  change (∫ x,e x ∂μ) ≤ (∫ x,m x+s x ∂μ) at hab
  rw [integral_add hi hsi] at hab
  exact ⟨heI,by linarith only [hab,hsA]⟩

/-- For B=1 choose ell=16+2 log(1/δ). Under the same s·d*+s²
reserve as (41), the integrated E' envelope is at most exp(-2s)/4. -/
theorem clip_bootstrap_calibration {C r ds s : ℝ} (hC : 0≤C) (hr : 0≤r)
    (hd : 1≤ds) (hs : 1≤s) (hmesh : (4096*(1+C))*(ds*s+s^2)*r ≤ 1) :
    let ell := 16+2*s
    2 ≤ ell ∧ 12*C*r*ell^2 ≤ 1 ∧ 12*C*r*ell*ds ≤ 1 ∧
      8*Real.exp (16-4*ell+12*C*r*ell^2*ds) ≤ Real.exp (-2*s)/4 := by
  intro ell
  have hs0 : 0≤s := zero_le_one.trans hs
  have hd0 : 0≤ds := zero_le_one.trans hd
  have ha : 0≤C*r := mul_nonneg hC hr
  have hb : 0≤C*ds*s*r := by positivity
  have hc : 0≤C*s^2*r := by positivity
  have hds : 0≤ds*s*r := by positivity
  have hsr : 0≤s^2*r := by positivity
  have he : ell ≤ 18*s := by dsimp [ell]; linarith only [hs]
  have he0 : 0≤ell := by dsimp [ell]; positivity
  have he2 := pow_le_pow_left₀ he0 he 2
  have h1 : 12*C*r*ell^2 ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_left he2 ha
    nlinarith only [hmesh,h',hb,hc,hds,hsr]
  have h2 : 12*C*r*ell*ds ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right he (mul_nonneg ha hd0)
    nlinarith only [hmesh,h',hb,hc,hds,hsr]
  have hsmall := mul_le_mul_of_nonneg_right h2 he0
  have hE : 16-4*ell+12*C*r*ell^2*ds ≤ -32-2*s := by
    dsimp [ell] at hsmall ⊢
    nlinarith only [hsmall,hs]
  have hE' := Real.exp_le_exp.mpr hE
  have he32 : 32 ≤ Real.exp 32 := by linarith only [Real.add_one_le_exp 32]
  have hpp := mul_le_mul_of_nonneg_right he32 (Real.exp_nonneg (-32-2*s))
  rw [←Real.exp_add,show 32+(-32-2*s) = -2*s by ring] at hpp
  exact ⟨by dsimp [ell]; linarith only [hs],h1,h2,by linarith only [hpp,hE']⟩

theorem clip_bootstrap_accuracy (μ : Measure Ω) [IsProbabilityMeasure μ] (e m : Ω → ℝ)
    (hme : Measurable e) (hmm : Measurable m) (he : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x) (hi : Integrable m μ)
    (hpoint : ∀ᵐ x ∂μ, (e x)^2 ≤ (1+e x)*m x)
    {s : ℝ} (hs : 0≤s) (hM : (∫ x,m x ∂μ) ≤ Real.exp (-2*s)/4) :
    Integrable e μ ∧ (∫ x,e x ∂μ) ≤ Real.exp (-s) := by
  obtain ⟨hI,h⟩ := clip_bootstrap_integral μ e m hme hmm he hm hi hpoint
  have he0 := Real.exp_pos (-s)
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have he2 : Real.exp (-2*s) = (Real.exp (-s))^2 := by rw [pow_two,←Real.exp_add]; congr 1; ring
  rw [he2] at hM
  have hsM := Real.sqrt_le_sqrt hM
  have hsqrt : Real.sqrt ((Real.exp (-s))^2/4) = Real.exp (-s)/2 := by
    rw [show (Real.exp (-s))^2/4=(Real.exp (-s)/2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hsM
  have hh := mul_le_mul_of_nonneg_left he1 he0.le
  exact ⟨hI,by nlinarith only [h,hsM,hM,hh,he0]⟩

end SqrtDiffusion.Simulation.CCDR
