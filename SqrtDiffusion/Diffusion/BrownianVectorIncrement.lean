import SqrtDiffusion.Diffusion.ResamplingGaussianNoise
import SqrtDiffusion.Diffusion.BrownianHistoryIndependence
import SqrtDiffusion.Posterior.GaussianKernel

/-! # Whole-vector Brownian increments on the actual labelled experiment

The scaled standard-Gaussian law includes repeated times. Full-prefix
independence is derived from the actual future-path factorization.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def brownianIncrement (s t : Icc a b) (ω : H × VectorPath a b ι) : E :=
  brownianValue t ω-brownianValue s ω

theorem measurable_brownianIncrement (s t : Icc a b) :
    Measurable (brownianIncrement (H := H) (ι := ι) s t) :=
  ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval s).comp measurable_snd)

private theorem vectorIncrement_path_law (hab : a≤b) {s t : Icc a b} (hst : s≤t) :
    (vectorPathLaw hab ι).map (fun w => w t-w s)=
      (stdGaussian E).map (fun g => Real.sqrt (t.val-s.val) • g) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · have hr : Real.sqrt (t.val-s.val)≠0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    have he : (fun w : VectorPath a b ι => w t-w s)=
        (fun g : E => Real.sqrt (t.val-s.val) • g) ∘ normalizedBrownianIncrement s t := by
      funext w
      simp only [Function.comp_apply,normalizedBrownianIncrement,smul_smul,mul_inv_cancel₀ hr,one_smul]
    rw [he,←Measure.map_map (by fun_prop) (measurable_normalizedBrownianIncrement s t),
      normalizedBrownianIncrement_law hab s t hlt]
  · simp

/-- Exact full-vector law, with no positive-gap division and no moment assumption on labels. -/
theorem brownianIncrement_law (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) :
    (μ.prod (vectorPathLaw hab ι)).map (brownianIncrement s t)=
      (stdGaussian E).map (fun g => Real.sqrt (t.val-s.val) • g) := by
  change (μ.prod (vectorPathLaw hab ι)).map ((fun w : VectorPath a b ι => w t-w s) ∘ Prod.snd)=_
  rw [←Measure.map_map (by fun_prop) measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  exact vectorIncrement_path_law hab hst

theorem indepFun_history_brownianIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) {X : Type*} [MeasurableSpace X]
    (f : H × VectorPath a b ι → X) (hf : Measurable[brownianHistoryFiltration hab s] f) :
    IndepFun f (brownianIncrement s t) (μ.prod (vectorPathLaw hab ι)) := by
  have he : Measurable (fun w : VectorPath s.val b ι => w ⟨t.val,hst,t.2.2⟩) :=
    ContinuousMap.measurable_eval _
  exact (indepFun_history_measurable_future hab μ s f hf).comp measurable_id he

theorem integrable_exp_inner_brownianIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (v : E) (lambda : ℝ) :
    Integrable (fun ω => Real.exp (lambda*⟪v,brownianIncrement s t ω⟫)) (μ.prod (vectorPathLaw hab ι)) := by
  have hi := Posterior.integrable_exp_inner_stdGaussian v (lambda*Real.sqrt (t.val-s.val))
  have hi' : Integrable (fun g : E => Real.exp (lambda*⟪v,Real.sqrt (t.val-s.val) • g⟫)) (stdGaussian E) := by
    simpa only [inner_smul_right,mul_assoc] using hi
  have hm : Integrable (fun x : E => Real.exp (lambda*⟪v,x⟫))
      ((stdGaussian E).map (fun g => Real.sqrt (t.val-s.val) • g)) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi'
  rw [←brownianIncrement_law hab μ hst] at hm
  exact (integrable_map_measure (by fun_prop) (measurable_brownianIncrement s t).aemeasurable).mp hm

theorem integral_exp_inner_brownianIncrement (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (v : E) (lambda : ℝ) :
    (∫ ω,Real.exp (lambda*⟪v,brownianIncrement s t ω⟫) ∂μ.prod (vectorPathLaw hab ι))=
      Real.exp (lambda^2*‖v‖^2*(t.val-s.val)/2) := by
  change (∫ ω,(fun x : E => Real.exp (lambda*⟪v,x⟫)) (brownianIncrement s t ω)
    ∂μ.prod (vectorPathLaw hab ι))=_
  rw [←integral_map (φ := brownianIncrement (H := H) (ι := ι) s t)
    (f := fun x : E => Real.exp (lambda*⟪v,x⟫)) (measurable_brownianIncrement s t).aemeasurable (by fun_prop),
    brownianIncrement_law hab μ hst,integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_smul_right]
  have he : (fun g : E => Real.exp (lambda*(Real.sqrt (t.val-s.val)*⟪v,g⟫)))=
      fun g => Real.exp ((lambda*Real.sqrt (t.val-s.val))*⟪v,g⟫) := by funext g; congr 1; ring
  rw [he,Posterior.integral_exp_inner_stdGaussian]
  congr 1
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hst)]
  ring

end SqrtDiffusion.Diffusion
