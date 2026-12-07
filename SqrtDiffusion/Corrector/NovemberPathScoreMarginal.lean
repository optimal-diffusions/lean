import SqrtDiffusion.Diffusion.WeakDriftEnergy

/-! The exact-law energy in the November physical comparison is precisely
the time integral of score MSE under the evaluation marginals. This is a
Tonelli identity, so finite pathwise energy is not an additional hypothesis. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι] {h : ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- Evaluation marginals of the actual path law, not the predictor-query law.
The change of integral order allows the full score-error budget to be used. -/
theorem pathScoreEnergy_eq_time_marginals (hh : 0 ≤ h) (P : Measure (VectorPath 0 h ι))
    [SFinite P] (mLearn m : ℝ → E → E)
    (hL : Measurable (fun p : Icc 0 h × E => mLearn p.1 p.2))
    (hm : Measurable (fun p : Icc 0 h × E => m p.1 p.2)) :
    (∫⁻ w,pathDriftEnergy mLearn m w ∂P) =
      ∫⁻ u in Icc (0:ℝ) h,∫⁻ y, ENNReal.ofReal (‖mLearn u y-m u y‖^2)
        ∂P.map (fun w => forcingExtension hh w u) := by
  let d := fun (t : Icc 0 h) (w : VectorPath 0 h ι) => mLearn t (w t)-m t (w t)
  have hv : Measurable (fun p : Icc 0 h × VectorPath 0 h ι => p.2 p.1) :=
    continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hd : Measurable (Function.uncurry d) :=
    (hL.comp (measurable_fst.prodMk hv)).sub (hm.comp (measurable_fst.prodMk hv))
  have hdz := measurable_intervalZero d hd
  have hmeas := (hdz.norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ u in Icc (0:ℝ) h,∫⁻ w,ENNReal.ofReal (‖intervalZero d u w‖^2) ∂P :=
      lintegral_lintegral_swap (hmeas.comp measurable_swap).aemeasurable
    _ = _ := ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have he : (fun w : VectorPath 0 h ι => forcingExtension hh w u) =
      fun w => w ⟨u,hu⟩ := funext fun w => forcingExtension_of_mem hh w hu
  have hsec : Measurable (fun y : E => ENNReal.ofReal (‖mLearn u y-m u y‖^2)) :=
    (((hL.comp ((measurable_const (a := (⟨u,hu⟩ : Icc 0 h))).prodMk measurable_id)).sub
      (hm.comp ((measurable_const (a := (⟨u,hu⟩ : Icc 0 h))).prodMk measurable_id))).norm.pow_const 2).ennreal_ofReal
  rw [he,lintegral_map hsec (continuous_eval_const _).measurable]
  apply lintegral_congr
  intro w
  simp only [intervalZero,hu,dite_true,d]

end SqrtDiffusion.Corrector.November
