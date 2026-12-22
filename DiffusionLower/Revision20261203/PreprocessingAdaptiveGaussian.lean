import DiffusionLower.Revision20261203.PreprocessingGaussianSplit
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The exact adaptive Gaussian posterior induction, expressed as an
identity of joint state/latent laws so that no conditioning on a null
transcript or measurable choice of an orthonormal frame is needed. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203

noncomputable section

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def probeUnit (P : V →L[ℝ] V) (a : V) : V := ‖P a‖⁻¹ • P a
def probeRead (P : V →L[ℝ] V) (a μ : V) (u : ℝ) : ℝ := ⟪a,μ⟫+‖P a‖*u

/-- The same normal innovation can be used syntactically even for a row
already known from the prior transcript: its scale and state change are
then both zero. -/
theorem gaussian_probe_uniform_lintegral (P : V →L[ℝ] V) (hP : GaussianResidualProjection P)
    (a μ : V) (F : ℝ × V → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (⟪a,μ+P z⟫,μ+P z) ∂stdGaussian V) =
      ∫⁻ u, ∫⁻ z, F (probeRead P a μ u, μ+u • probeUnit P a+
        gaussianRemoveDirection P (probeUnit P a) z) ∂stdGaussian V ∂gaussianReal 0 1 := by
  by_cases h : P a=0
  · have hv : probeUnit P a=0 := by simp [probeUnit,h]
    have hR : gaussianRemoveDirection P (probeUnit P a)=P := by
      rw [hv]
      ext z i
      simp [gaussianRemoveDirection]
    have hr (u : ℝ) : probeRead P a μ u=⟪a,μ⟫ := by simp [probeRead,h]
    have hR' : gaussianRemoveDirection P 0=P := hv ▸ hR
    simp_rw [gaussian_residual_zero_row P hP a μ h,hr,hv,hR',smul_zero,add_zero]
    rw [lintegral_const,measure_univ,mul_one]
  · exact gaussian_residual_probe_lintegral P hP a μ h F hF

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The law of the actual unknown Gaussian together with the saved state
after one further adaptive linear measurement. When iterated, the old state
can include data-generation randomness and the entire earlier transcript. -/
theorem adaptive_gaussian_posterior_step (ν : Measure S) [IsProbabilityMeasure ν]
    (mean row : S → V) (proj : S → V →L[ℝ] V)
    (hMean : Measurable mean) (hRow : Measurable row) (hProj : Measurable proj)
    (hP : ∀ᵐ s ∂ν, GaussianResidualProjection (proj s))
    (next : S × ℝ → T) (hNext : Measurable next)
    (mean' : T → V) (proj' : T → V →L[ℝ] V)
    (hMean' : Measurable mean') (hProj' : Measurable proj')
    (hNewMean : ∀ s u, mean' (next (s,probeRead (proj s) (row s) (mean s) u)) =
      mean s+u • probeUnit (proj s) (row s))
    (hNewProj : ∀ s u, proj' (next (s,probeRead (proj s) (row s) (mean s) u)) =
      gaussianRemoveDirection (proj s) (probeUnit (proj s) (row s)))
    (hRead : Measurable (fun p : S × ℝ => probeRead (proj p.1) (row p.1) (mean p.1) p.2)) :
    let ν' := (ν.prod (gaussianReal 0 1)).map
      (fun p : S × ℝ => next (p.1,probeRead (proj p.1) (row p.1) (mean p.1) p.2))
    let latent := (ν.prod (stdGaussian V)).map (fun p : S × V => (p.1,mean p.1+proj p.1 p.2))
    latent.map (fun p : S × V => (next (p.1,⟪row p.1,p.2⟫),p.2)) =
      (ν'.prod (stdGaussian V)).map (fun p : T × V => (p.1,mean' p.1+proj' p.1 p.2)) := by
  intro ν' latent
  let a := fun p : S × V => (p.1,mean p.1+proj p.1 p.2)
  let b := fun p : S × V => (next (p.1,⟪row p.1,p.2⟫),p.2)
  let c := fun p : S × ℝ => next (p.1,probeRead (proj p.1) (row p.1) (mean p.1) p.2)
  let e := fun p : T × V => (p.1,mean' p.1+proj' p.1 p.2)
  have ha : Measurable a := by
    unfold a
    have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
    exact measurable_fst.prodMk ((hMean.comp measurable_fst).add
      (hEval.measurable.comp ((hProj.comp measurable_fst).prodMk measurable_snd)))
  have hb : Measurable b := by
    unfold b
    have hInner : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := by fun_prop
    exact (hNext.comp (measurable_fst.prodMk
      (hInner.measurable.comp ((hRow.comp measurable_fst).prodMk measurable_snd)))).prodMk measurable_snd
  have hc : Measurable c := hNext.comp (measurable_fst.prodMk hRead)
  have he : Measurable e := by
    unfold e
    have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
    exact measurable_fst.prodMk ((hMean'.comp measurable_fst).add
      (hEval.measurable.comp ((hProj'.comp measurable_fst).prodMk measurable_snd)))
  change ((ν.prod (stdGaussian V)).map a).map b =
    (((ν.prod (gaussianReal 0 1)).map c).prod (stdGaussian V)).map e
  rw [Measure.map_map hb ha]
  ext E hE
  let f := E.indicator (fun _ : T × V => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE,← lintegral_indicator_one hE]
  change (∫⁻ p, f p ∂((ν.prod (stdGaussian V)).map (b ∘ a))) =
    ∫⁻ p, f p ∂(((ν.prod (gaussianReal 0 1)).map c).prod (stdGaussian V)).map e
  rw [lintegral_map hf (hb.comp ha),lintegral_map hf he]
  have hfa : Measurable (fun p : S × V => f ((b ∘ a) p)) := hf.comp (hb.comp ha)
  have hfe : Measurable (fun p : T × V => f (e p)) := hf.comp he
  rw [lintegral_prod _ hfa.aemeasurable,lintegral_prod _ hfe.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' hfe) hc]
  have hR : Measurable (fun p : S × ℝ => ∫⁻ z, f (e (c p,z)) ∂stdGaussian V) :=
    (Measurable.lintegral_prod_right' hfe).comp hc
  rw [lintegral_prod _ hR.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hP] with s hPs
  let F := fun p : ℝ × V => f (next (s,p.1),p.2)
  have hF : Measurable F := hf.comp ((hNext.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  change (∫⁻ z, F (⟪row s,mean s+proj s z⟫,mean s+proj s z) ∂stdGaussian V) = _
  rw [gaussian_probe_uniform_lintegral (proj s) hPs (row s) (mean s) F hF]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro z
  simp only [F,e,c,hNewMean,hNewProj]

end
end DiffusionLower.Revision20261203
