import SqrtDiffusion.Diffusion.BrownianIntervalCharacterization
import SqrtDiffusion.Diffusion.ForcingRestrictionContinuity

/-! # Centered later restrictions, retaining the new left-endpoint increment -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)

def centeredRestriction (w : ScalarPath a b) : ScalarPath c d :=
  forcingRestriction hac hdb w - ContinuousMap.const _ (w ⟨c,hac,hcd.trans hdb⟩)

theorem centeredRestriction_apply (w : ScalarPath a b) (t : Icc c d) :
    centeredRestriction hac hdb hcd w t =
      w ⟨t.val,hac.trans t.property.1,t.property.2.trans hdb⟩ - w ⟨c,hac,hcd.trans hdb⟩ := rfl

theorem measurable_centeredRestriction : Measurable (centeredRestriction hac hdb hcd) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem centeredRestriction_gaussian (hab : a ≤ b) :
    IsGaussianProcess (fun t (w : ScalarPath a b) => centeredRestriction hac hdb hcd w t)
      (scalarPathLaw hab) := by
  classical
  apply (scalar_isGaussianProcess hab).of_isGaussianProcess
  intro t
  let s : Icc a b := ⟨t.val,hac.trans t.property.1,t.property.2.trans hdb⟩
  let u : Icc a b := ⟨c,hac,hcd.trans hdb⟩
  refine ⟨{s,u},ContinuousLinearMap.proj ⟨s,by simp⟩ -
    ContinuousLinearMap.proj ⟨u,by simp⟩,?_⟩
  intro w
  rfl

theorem centeredRestriction_mean (hab : a ≤ b) (t : Icc c d) :
    (∫ w : ScalarPath a b, centeredRestriction hac hdb hcd w t ∂scalarPathLaw hab) = 0 := by
  simp only [centeredRestriction_apply]
  rw [integral_sub (scalar_eval_hasGaussianLaw hab _).integrable
    (scalar_eval_hasGaussianLaw hab _).integrable,scalar_eval_mean,scalar_eval_mean,sub_self]

theorem centeredRestriction_covariance (hab : a ≤ b) (s t : Icc c d) :
    cov[fun w : ScalarPath a b => centeredRestriction hac hdb hcd w s,
      fun w : ScalarPath a b => centeredRestriction hac hdb hcd w t;scalarPathLaw hab] =
        min (s.val-c) (t.val-c) := by
  simp only [centeredRestriction_apply]
  rw [covariance_fun_sub_fun_sub (scalar_eval_hasGaussianLaw hab _).memLp_two
    (scalar_eval_hasGaussianLaw hab _).memLp_two (scalar_eval_hasGaussianLaw hab _).memLp_two
    (scalar_eval_hasGaussianLaw hab _).memLp_two]
  simp only [scalar_eval_covariance]
  have hs : c-a ≤ s.val-a := sub_le_sub_right s.property.1 a
  have ht : c-a ≤ t.val-a := sub_le_sub_right t.property.1 a
  rw [min_eq_right hs,min_eq_left ht,min_self]
  by_cases hst : s.val ≤ t.val
  · rw [min_eq_left (sub_le_sub_right hst a),min_eq_left (sub_le_sub_right hst c)]
    ring
  · rw [min_eq_right (sub_le_sub_right (le_of_not_ge hst) a),
      min_eq_right (sub_le_sub_right (le_of_not_ge hst) c)]
    ring

theorem scalarPathLaw_centeredRestriction (hab : a ≤ b) :
    (scalarPathLaw hab).map (centeredRestriction hac hdb hcd) = scalarPathLaw hcd := by
  have hm := measurable_centeredRestriction hac hdb hcd
  have : IsProbabilityMeasure ((scalarPathLaw hab).map (centeredRestriction hac hdb hcd)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply scalarPathLaw_unique hcd
  · constructor
    intro I
    have hG := (centeredRestriction_gaussian hac hdb hcd hab).hasGaussianLaw I
    have hI : Measurable (fun w : ScalarPath c d => I.restrict (fun x => w x)) :=
      Measurable.of_eval (fun i : I => ContinuousMap.measurable_eval i.val)
    constructor
    · exact hI.aemeasurable
    · rw [Measure.map_map hI hm]
      exact hG.isGaussian_map
  · intro t
    rw [integral_map hm.aemeasurable (ContinuousMap.measurable_eval t).aestronglyMeasurable]
    exact centeredRestriction_mean hac hdb hcd hab t
  · intro s t
    rw [covariance_map_fun (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable hm.aemeasurable]
    exact centeredRestriction_covariance hac hdb hcd hab s t

end SqrtDiffusion.Diffusion.Brownian
