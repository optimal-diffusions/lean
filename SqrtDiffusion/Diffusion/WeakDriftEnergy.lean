import SqrtDiffusion.Diffusion.CanonicalWeakLaw

/-! Literal extended and real drift-difference energies on physical paths.
Joint Borel measurability and original local boundedness derive all section
integrability and conversion identities, without any probability hypothesis. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Literal squared physical drift difference integrated over the source interval. -/
def pathDriftEnergy (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : VectorPath 0 h ι) : ℝ≥0∞ :=
  ∫⁻ u in Icc (0 : ℝ) h,ENNReal.ofReal
    (‖intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u w‖^2)

/-- The corresponding literal ordinary physical path energy. -/
def pathDriftEnergyReal (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (w : VectorPath 0 h ι) : ℝ :=
  ∫ u in Icc (0 : ℝ) h,
    ‖intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u w‖^2

private theorem measurable_physicalDriftDifference_zero
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g)) :
    Measurable (fun p : ℝ × VectorPath 0 h ι =>
      intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) p.1 p.2) := by
  apply measurable_intervalZero
  have he : Measurable (fun p : Icc (0 : ℝ) h × VectorPath 0 h ι => p.2 p.1) :=
    continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst)
  have hm := (measurable_subtype_coe.comp measurable_fst).prodMk he
  exact (hfm.comp hm).sub (hgm.comp hm)

/-- The actual extended path energy is measurable, without a bound hypothesis. -/
theorem measurable_pathDriftEnergy
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g)) :
    Measurable (pathDriftEnergy (h := h) f g) :=
  ((measurable_physicalDriftDifference_zero f g hfm hgm).norm.pow_const 2).ennreal_ofReal.lintegral_prod_left'

/-- The actual real path energy is measurable, without a bound hypothesis. -/
theorem measurable_pathDriftEnergyReal
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g)) :
    Measurable (pathDriftEnergyReal (h := h) f g) :=
  ((measurable_physicalDriftDifference_zero f g hfm hgm).norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable

/-- Original local boundedness supplies actual squared drift-difference section
integrability along every continuous physical path. -/
theorem integrable_physicalDriftDifference_sq
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (w : VectorPath 0 h ι) :
    Integrable (fun u =>
      ‖intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u w‖^2)
      (volume.restrict (Icc (0 : ℝ) h)) := by
  obtain ⟨Cf,hCf,hbf⟩ := hf.bound_along_path w
  obtain ⟨Cg,hCg,hbg⟩ := hg.bound_along_path w
  have hb (u : ℝ) :
      ‖intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u w‖≤Cf+Cg := by
    by_cases hu : u∈Icc (0 : ℝ) h
    · simp only [intervalZero,hu,dite_true]
      exact (norm_sub_le _ _).trans (add_le_add (hbf ⟨u,hu⟩) (hbg ⟨u,hu⟩))
    · simpa only [intervalZero,hu,dite_false,norm_zero] using add_nonneg hCf hCg
  have hm := (measurable_physicalDriftDifference_zero f g hfm hgm).comp
    (measurable_id.prodMk (measurable_const (a := w)))
  apply Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable ((Cf+Cg)^2)
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2

/-- The actual real physical energy is nonnegative at every input path. -/
theorem pathDriftEnergyReal_nonneg
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) :
    0≤pathDriftEnergyReal f g w := integral_nonneg fun _ => sq_nonneg _

/-- The literal extended energy is the ofReal of the literal ordinary energy;
its section integrability follows from the original source local bounds. -/
theorem ofReal_pathDriftEnergyReal
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (w : VectorPath 0 h ι) :
    ENNReal.ofReal (pathDriftEnergyReal f g w)=pathDriftEnergy f g w :=
  ofReal_integral_eq_lintegral_ofReal (integrable_physicalDriftDifference_sq f g hfm hgm hf hg w)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

end SqrtDiffusion.Diffusion
