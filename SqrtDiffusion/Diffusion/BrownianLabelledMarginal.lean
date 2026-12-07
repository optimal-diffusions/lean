import SqrtDiffusion.Diffusion.BrownianVectorIncrement

/-! # Original-reference Brownian marginal retaining the full initial label -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

/-- Canonical value law uses zero initial value only almost everywhere. -/
theorem vectorPathLaw_value (hab : a ≤ b) (t : Icc a b) :
    (vectorPathLaw hab ι).map (fun w => w t) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun g => Real.sqrt (t.val - a) • g) := by
  let s : Icc a b := ⟨a, le_rfl, hab⟩
  have hi := brownianIncrement_law (ι := ι) hab (Measure.dirac ())
    (s := s) (t := t) (show s ≤ t from t.property.1)
  change ((Measure.dirac ()).prod (vectorPathLaw hab ι)).map
    ((fun w : VectorPath a b ι => w t - w s) ∘ Prod.snd) = _ at hi
  rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul] at hi
  calc
    _ = (vectorPathLaw hab ι).map (fun w => w t - w s) := by
      apply Measure.map_congr
      filter_upwards [vectorPathLaw_initial (ι := ι) hab] with w hw
      simp only [s, hw, sub_zero]
    _ = _ := hi

/-- Joint label/value law, rather than a marginal assertion discarding labels. -/
theorem labelled_brownianValue_law (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) :
    (μ.prod (vectorPathLaw hab ι)).map (fun w => (w.1, brownianValue t w)) =
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun q => (q.1, Real.sqrt (t.val - a) • q.2)) := by
  change (μ.prod (vectorPathLaw hab ι)).map (Prod.map id (fun w => w t)) = _
  rw [← Measure.map_prod_map μ (vectorPathLaw hab ι) measurable_id (ContinuousMap.measurable_eval t),
    Measure.map_id, vectorPathLaw_value hab t]
  simpa only [Measure.map_id, Prod.map_def, id_eq] using
    Measure.map_prod_map μ (stdGaussian (EuclideanSpace ℝ ι)) measurable_id
      (show Measurable (fun g : EuclideanSpace ℝ ι => Real.sqrt (t.val - a) • g) by fun_prop)

/-- Deterministic scaling preserves the label jointly, including zero scale/time. -/
theorem labelled_scaled_brownianValue_law (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) (c : ℝ) :
    (μ.prod (vectorPathLaw hab ι)).map (fun w => (w.1, c • brownianValue t w)) =
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun q => (q.1, (c * Real.sqrt (t.val - a)) • q.2)) := by
  have hh := congrArg (Measure.map (fun q : H × EuclideanSpace ℝ ι => (q.1, c • q.2)))
    (labelled_brownianValue_law hab μ t)
  have hm : Measurable (fun w : H × VectorPath a b ι => (w.1, brownianValue t w)) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval t).comp measurable_snd)
  rw [Measure.map_map (by fun_prop) hm,
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  simpa only [Function.comp_def, smul_smul] using hh

/-- Genuine joint Gaussian L1 transports to the original labelled path law. -/
theorem labelled_scaled_brownianValue_integral (hab : a ≤ b) (μ : Measure H)
    [IsProbabilityMeasure μ] (t : Icc a b) (c : ℝ)
    (Phi : H × EuclideanSpace ℝ ι → ℝ) (hPhi : Measurable Phi)
    (hi : Integrable (fun q : H × EuclideanSpace ℝ ι =>
      Phi (q.1, (c * Real.sqrt (t.val - a)) • q.2))
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι)))) :
    Integrable (fun w => Phi (w.1, c • brownianValue t w)) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ w, Phi (w.1, c • brownianValue t w) ∂μ.prod (vectorPathLaw hab ι)) =
      ∫ q : H × EuclideanSpace ℝ ι, Phi (q.1, (c * Real.sqrt (t.val - a)) • q.2)
        ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hQ : Measurable (fun w : H × VectorPath a b ι => (w.1, c • brownianValue t w)) :=
    measurable_fst.prodMk (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul c)
  have hG : Measurable (fun q : H × EuclideanSpace ℝ ι =>
      (q.1, (c * Real.sqrt (t.val - a)) • q.2)) := by fun_prop
  have hm := (integrable_map_measure hPhi.aestronglyMeasurable hG.aemeasurable).mpr hi
  rw [← labelled_scaled_brownianValue_law hab μ t c] at hm
  refine ⟨(integrable_map_measure hPhi.aestronglyMeasurable hQ.aemeasurable).mp hm, ?_⟩
  rw [← integral_map hQ.aemeasurable hPhi.aestronglyMeasurable,
    labelled_scaled_brownianValue_law hab μ t c,
    integral_map hG.aemeasurable hPhi.aestronglyMeasurable]

/-- Conditional section L1 and the integral of the norm, not cancellation of
signed means, give genuine product L1 before Fubini and law transport. -/
theorem labelled_scaled_brownianValue_integral_of_sections (hab : a ≤ b) (μ : Measure H)
    [IsProbabilityMeasure μ] (t : Icc a b) (c : ℝ)
    (Phi : H × EuclideanSpace ℝ ι → ℝ) (hPhi : Measurable Phi)
    (hsections : ∀ᵐ label ∂μ, Integrable (fun g : EuclideanSpace ℝ ι =>
      Phi (label, (c * Real.sqrt (t.val - a)) • g)) (stdGaussian (EuclideanSpace ℝ ι)))
    (hnorm : Integrable (fun label => ∫ g : EuclideanSpace ℝ ι,
      ‖Phi (label, (c * Real.sqrt (t.val - a)) • g)‖ ∂stdGaussian (EuclideanSpace ℝ ι)) μ) :
    Integrable (fun w => Phi (w.1, c • brownianValue t w)) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ w, Phi (w.1, c • brownianValue t w) ∂μ.prod (vectorPathLaw hab ι)) =
      ∫ label, ∫ g : EuclideanSpace ℝ ι, Phi (label, (c * Real.sqrt (t.val - a)) • g)
        ∂stdGaussian (EuclideanSpace ℝ ι) ∂μ := by
  have hm : Measurable (fun q : H × EuclideanSpace ℝ ι =>
      Phi (q.1, (c * Real.sqrt (t.val - a)) • q.2)) := hPhi.comp (by fun_prop)
  have hi := (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hsections, hnorm⟩
  obtain ⟨hpath, heq⟩ := labelled_scaled_brownianValue_integral hab μ t c Phi hPhi hi
  exact ⟨hpath, heq.trans (integral_prod _ hi)⟩

/-- Uniform nonnegative conditional moments transport with genuine integrability. -/
theorem labelled_scaled_brownianValue_integral_le (hab : a ≤ b) (μ : Measure H)
    [IsProbabilityMeasure μ] (t : Icc a b) (c C : ℝ)
    (Phi : H × EuclideanSpace ℝ ι → ℝ) (hPhi : Measurable Phi)
    (hPhi0 : ∀ q, 0 ≤ Phi q)
    (hsections : ∀ᵐ label ∂μ, Integrable (fun g : EuclideanSpace ℝ ι =>
      Phi (label, (c * Real.sqrt (t.val - a)) • g)) (stdGaussian (EuclideanSpace ℝ ι)))
    (hbound : ∀ᵐ label ∂μ, (∫ g : EuclideanSpace ℝ ι,
      Phi (label, (c * Real.sqrt (t.val - a)) • g) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ C) :
    Integrable (fun w => Phi (w.1, c • brownianValue t w)) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ w, Phi (w.1, c • brownianValue t w) ∂μ.prod (vectorPathLaw hab ι)) ≤ C := by
  let F := fun q : H × EuclideanSpace ℝ ι => Phi (q.1, (c * Real.sqrt (t.val - a)) • q.2)
  have hm : Measurable F := hPhi.comp (by fun_prop)
  have hnonneg (label : H) : 0 ≤ ∫ g, F (label, g) ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg (fun g => hPhi0 _)
  have hint : Integrable (fun label => ∫ g, F (label, g) ∂stdGaussian (EuclideanSpace ℝ ι)) μ :=
    (integrable_const C).mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (by filter_upwards [hbound] with label hl; rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg label)]; exact hl)
  have hn : Integrable (fun label => ∫ g : EuclideanSpace ℝ ι,
      ‖Phi (label, (c * Real.sqrt (t.val - a)) • g)‖ ∂stdGaussian (EuclideanSpace ℝ ι)) μ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hPhi0 _)] using hint
  obtain ⟨hi, he⟩ := labelled_scaled_brownianValue_integral_of_sections hab μ t c Phi hPhi hsections hn
  refine ⟨hi, he.trans_le ?_⟩
  exact (integral_mono_ae hint (integrable_const C) hbound).trans_eq (by simp)

end SqrtDiffusion.Diffusion
