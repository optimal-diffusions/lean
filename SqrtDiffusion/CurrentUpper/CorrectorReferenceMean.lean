import SqrtDiffusion.CurrentUpper.GuideLocalBounds
import SqrtDiffusion.CurrentUpper.GuideReference
import SqrtDiffusion.CurrentUpper.ParametrixBaseAccess

/-! The parametrix mean computed from the reference forcing equals the
literal guide mean at every source time, by their genuine first moments. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.Simulation.OneCoin

theorem affineReference_firstMoment {d : ℕ} {h eta : ℝ} (hh : 0≤h) (heta : 0≤eta)
    (mean : VectorPath 0 h (Fin d)) (t : Icc (0:ℝ) h) :
    let μ:=(Measure.dirac ()).prod (vectorPathLaw hh (Fin d))
    Integrable (fun w => affineReference hh heta mean w t) μ ∧
      (∫ w,affineReference hh heta mean w t ∂μ)=mean t := by
  intro μ
  let c:=Real.sqrt (1-Real.exp (-2*eta*t.val))
  let draw : E d → E d:=fun g => mean t+c • g
  have hd : Measurable draw:=by unfold draw; fun_prop
  have hdi : Integrable draw (stdGaussian (E d)):=
    (integrable_const _).add ((IsGaussian.integrable_id (μ:=stdGaussian (E d))).smul c)
  have hev : Measurable (fun w => affineReference hh heta mean w t):=
    (ContinuousMap.measurable_eval t).comp (measurable_affineReference hh heta mean)
  have hlaw:=affineReference_marginal hh heta mean t
  have hi : Integrable id (μ.map (fun w => affineReference hh heta mean w t)):=by
    rw [hlaw,integrable_map_measure aestronglyMeasurable_id hd.aemeasurable]
    exact hdi
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hev.aemeasurable).mp hi,?_⟩
  have he:=integral_map (μ:=μ) hev.aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (id : E d → E d)
      (μ.map (fun w => affineReference hh heta mean w t)))
  change (∫ y,id y ∂μ.map (fun w => affineReference hh heta mean w t))=
    (∫ w,affineReference hh heta mean w t ∂μ) at he
  rw [← he,hlaw]
  change (∫ y,id y ∂(stdGaussian (E d)).map draw)=mean t
  rw [integral_map hd.aemeasurable aestronglyMeasurable_id]
  change (∫ g : E d,mean t+c • g ∂stdGaussian (E d))=mean t
  have hnoise : Integrable (fun g : E d => c • g) (stdGaussian (E d)):=
    (IsGaussian.integrable_id (μ:=stdGaussian (E d))).smul c
  rw [integral_add (f:=fun _ : E d => mean t) (g:=fun g : E d => c • g) (integrable_const _) hnoise]
  have hz : (∫ g : E d,c • g ∂stdGaussian (E d))=0 := by
    change (∫ g : E d,c • id g ∂stdGaussian (E d))=0
    rw [integral_smul]
    simp only [id_eq,integral_id_stdGaussian,smul_zero]
  rw [hz]
  simp

theorem parametrix_sourceGuide_eq_boundedGuide {d : ℕ} {h eta M : ℝ}
    (hh : 0≤h) (heta : 0<eta) (heta1 : eta≤1) (hh8 : h≤1/8) (hM : 0≤M)
    (z cache : E d) (v : ℝ → E d) (hvi : Integrable v volume) (hvm : Measurable v)
    (hvb : ∀ t,‖v t‖≤M) :
    EqOn (parametrixSourceGuide eta h z (boundedGuideForce eta cache v))
      (boundedGuideMean eta z cache v) (Icc (0:ℝ) h) := by
  let C:=M+3*Real.exp h*‖cache‖
  have hC : 0≤C:=by dsimp [C]; positivity
  let force:=boundedGuideForce eta cache v
  have hF:=measurable_boundedGuideForce eta cache v hvm
  have hFb : ∀ t∈Icc (0:ℝ) h,‖force t‖≤C:=fun t ht =>
    boundedGuideForce_bound heta.le heta1 hh8 cache v hvb ht
  have hsol:=boundedGuidePath_weak hh heta.le hM z cache v hvi hvb
  intro t ht
  have hb:=parametrix_base_mean hh heta hC z force (hF.comp measurable_subtype_coe) hFb hsol ⟨t,ht⟩
  have hm:=affineReference_firstMoment hh heta.le (boundedGuidePath h eta z cache v hvi) ⟨t,ht⟩
  exact hb.2.symm.trans hm.2

end SqrtDiffusion.CurrentUpper
