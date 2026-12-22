import SqrtDiffusion.CurrentUpper.GuideDerivative
import SqrtDiffusion.Corrector.NovemberGuideMeanDerivative

/-! The literal lagged reference mean for an arbitrary bounded Borel velocity.
The eta=1 derivative follows from cancellation, without pulling back null sets. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Simulation.OneCoin

def guideDisplacement {d : ℕ} (cache : E d) (v : ℝ → E d) (t : ℝ) : E d :=
  (∫ u in (0:ℝ)..t,v u)-(Real.exp t-1) • cache

def boundedGuideMean {d : ℕ} (eta : ℝ) (z cache : E d) (v : ℝ → E d) : ℝ → E d :=
  guidingMeanFromDisplacement eta z cache (guideDisplacement cache v)

def boundedGuideForce {d : ℕ} (eta : ℝ) (cache : E d) (v : ℝ → E d) (t : ℝ) : E d :=
  forcing eta t cache (v (lag eta t)-Real.exp (lag eta t) • cache)

@[simp] theorem boundedGuideMean_zero {d : ℕ} (eta : ℝ) (z cache : E d) (v : ℝ → E d) :
    boundedGuideMean eta z cache v 0=z := by
  simp [boundedGuideMean,guidingMeanFromDisplacement,gaussianReferenceMean,guideDisplacement,lag]

theorem boundedGuideMean_absolutelyContinuous {d : ℕ} {h M : ℝ} (hM : 0≤M)
    (eta : ℝ) (z cache : E d) (v : ℝ → E d) (hi : Integrable v volume)
    (hb : ∀ t,‖v t‖≤M) :
    AbsolutelyContinuousOnInterval (boundedGuideMean eta z cache v) 0 h := by
  have hp:=bounded_primitive_lipschitz v hi M hM hb
  have hl : LipschitzWith ‖1-eta‖₊ (lag eta) := lipschitzWith_smul (1-eta)
  have hpl:=(hp.comp hl).lipschitzOnWith.absolutelyContinuousOnInterval (a:=0) (b:=h)
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-eta*t)):=by fun_prop
  have he2 : ContDiff ℝ 1 (fun t : ℝ => Real.exp t-Real.exp (-eta*t)):=by fun_prop
  have he3 : ContDiff ℝ 1 (fun t : ℝ => Real.exp (lag eta t)-1):=by unfold lag; fun_prop
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => cache) 0 h :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => cache)).contDiffOn.absolutelyContinuousOnInterval
  have hz : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) 0 h :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => z)).contDiffOn.absolutelyContinuousOnInterval
  have hd := hpl.sub (he3.contDiffOn.absolutelyContinuousOnInterval.smul hc)
  exact ((he.contDiffOn.absolutelyContinuousOnInterval.smul hz).add
    (he2.contDiffOn.absolutelyContinuousOnInterval.smul hc)).add
    (he.contDiffOn.absolutelyContinuousOnInterval.smul hd)

theorem boundedGuideMean_ae_derivative {d : ℕ} (eta : ℝ) (z cache : E d)
    (v : ℝ → E d) (hi : Integrable v volume) :
    ∀ᵐ t : ℝ,HasDerivAt (boundedGuideMean eta z cache v)
      (boundedGuideForce eta cache v t-eta • boundedGuideMean eta z cache v t) t := by
  by_cases he : eta=1
  · subst eta
    filter_upwards [] with t
    simpa only [boundedGuideMean,boundedGuideForce,forcing_one,one_smul] using
      guideMean_hasDerivAt_one t z cache (guideDisplacement cache v)
  · have hp:=LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable
    have hlag:=ae_under_nonconstant_lag he hp
    filter_upwards [hlag] with t ht
    have hD : HasDerivAt (guideDisplacement cache v)
        (v (lag eta t)-Real.exp (lag eta t) • cache) (lag eta t) := by
      exact (ht 0).sub (((Real.hasDerivAt_exp (lag eta t)).sub_const 1).smul_const cache)
    exact guideMean_hasDerivAt eta t z cache _ _ hD

theorem measurable_boundedGuideForce {d : ℕ} (eta : ℝ) (cache : E d) (v : ℝ → E d)
    (hv : Measurable v) : Measurable (boundedGuideForce eta cache v) := by
  unfold boundedGuideForce forcing scale lag
  fun_prop

end SqrtDiffusion.CurrentUpper
