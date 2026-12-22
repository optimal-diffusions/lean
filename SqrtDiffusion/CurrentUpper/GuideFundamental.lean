import SqrtDiffusion.CurrentUpper.GuideMean

/-! The integral equation of the general lagged mean follows from genuine
absolute continuity and its proved almost-everywhere derivative. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin

theorem ac_integral_of_ae_derivative {d : ℕ} {h : ℝ} (hh : 0≤h)
    (f df : ℝ → E d) (hAC : AbsolutelyContinuousOnInterval f 0 h)
    (hd : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → HasDerivAt f (df t) t) :
    IntervalIntegrable df volume 0 h ∧
      ∀ t∈Icc (0:ℝ) h,f t=f 0+∫ u in (0:ℝ)..t,df u := by
  have he : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → intervalACDerivative h f t=df t := by
    filter_upwards [hd] with t ht htI
    rw [intervalACDerivative,indicator_of_mem htI]
    apply PiLp.ext
    intro i
    exact ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv
  have hi := (integrable_intervalACDerivative h hh f hAC).intervalIntegrable (a:=0) (b:=h)
  have hri : ∀ᵐ t : ℝ ∂volume.restrict (uIoc (0:ℝ) h),intervalACDerivative h f t=df t := by
    apply (ae_restrict_iff' measurableSet_uIoc).2
    filter_upwards [he] with t ht htI
    rw [uIoc_of_le hh] at htI
    exact ht ⟨htI.1.le,htI.2⟩
  refine ⟨hi.congr_ae hri,?_⟩
  intro t ht
  rw [← intervalACExtension_eqOn h hh f hAC ht]
  unfold intervalACExtension
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with u hu huI
  rw [uIoc_of_le ht.1] at huI
  exact hu ⟨huI.1.le,huI.2.trans ht.2⟩

theorem boundedGuideMean_fundamental {d : ℕ} {h M : ℝ} (hh : 0≤h) (hM : 0≤M)
    (eta : ℝ) (z cache : E d) (v : ℝ → E d) (hi : Integrable v volume)
    (hb : ∀ t,‖v t‖≤M) :
    IntervalIntegrable (fun t => boundedGuideForce eta cache v t-
      eta • boundedGuideMean eta z cache v t) volume 0 h ∧
      ∀ t∈Icc (0:ℝ) h,boundedGuideMean eta z cache v t=z+
        ∫ u in (0:ℝ)..t,boundedGuideForce eta cache v u-eta • boundedGuideMean eta z cache v u := by
  have H:=ac_integral_of_ae_derivative hh (boundedGuideMean eta z cache v)
    (fun t => boundedGuideForce eta cache v t-eta • boundedGuideMean eta z cache v t)
    (boundedGuideMean_absolutelyContinuous hM eta z cache v hi hb)
    ((boundedGuideMean_ae_derivative eta z cache v hi).mono (fun _ h _ => h))
  simpa only [boundedGuideMean_zero] using H

end SqrtDiffusion.CurrentUpper
