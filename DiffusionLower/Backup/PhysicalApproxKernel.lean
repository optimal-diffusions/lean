import DiffusionLower.Backup.ApproximatePotential

/-! # The literal measurable physical approximate row
D3 of the independently reviewed physical implementation contract, released
by the coordinator after distinct statement review on 2026-10-17. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def approxCenter (f : Query d → Euc d) (t delta : ℝ) (y : Euc d) : Euc d :=
  y+delta • f (t+delta,y)

theorem measurable_approxCenter {f : Query d → Euc d} (hf : Measurable f) (t delta : ℝ) :
    Measurable (approxCenter f t delta) :=
  measurable_id.add ((hf.comp (measurable_const.prodMk measurable_id)).const_smul delta)

def physicalApproxPotential (f : Query d → Euc d) (t delta B : ℝ) (y x : Euc d) : ℝ :=
  approxPotential f t delta B y (approxCenter f t delta y) x

theorem measurable_physicalApproxPotential {f : Query d → Euc d} (hf : Measurable f)
    (t delta B : ℝ) : Measurable (Function.uncurry (physicalApproxPotential f t delta B)) :=
  (measurable_approxPotential hf t delta B).comp (measurable_fst.prodMk
    (((measurable_approxCenter hf t delta).comp measurable_fst).prodMk measurable_snd))

def physicalApproxNormalizer (f : Query d → Euc d) (t delta B : ℝ) (y : Euc d) : ℝ :=
  ∫ x, Real.exp (physicalApproxPotential f t delta B y x)
    ∂arcGaussian (approxCenter f t delta y) (reverseVariance t delta)

theorem measurable_physicalApproxNormalizer {f : Query d → Euc d} (hf : Measurable f)
    (t delta B : ℝ) : Measurable (physicalApproxNormalizer f t delta B) :=
  measurable_integral_arcGaussian (measurable_approxCenter hf t delta) (reverseVariance t delta)
    (measurable_physicalApproxPotential hf t delta B).exp

theorem physicalApproxPotential_bound {f : Query d → Euc d} (hf : Measurable f)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y x : Euc d) :
    |physicalApproxPotential f t delta B y x| ≤ B :=
  approxPotential_abs_le hf t delta hB y (approxCenter f t delta y) x

theorem physicalApproxNormalizer_pos {f : Query d → Euc d} (hf : Measurable f)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y : Euc d) :
    0 < physicalApproxNormalizer f t delta B y :=
  integral_exp_pos (integrable_exp_of_abs_bounded _
    ((measurable_physicalApproxPotential hf t delta B).comp (measurable_const.prodMk measurable_id))
    (physicalApproxPotential_bound hf t delta hB y))

def physicalApproxKernel (f : Query d → Euc d) (t delta B : ℝ) : Kernel (Euc d) (Euc d) :=
  (Kernel.const (Euc d) (volume : Measure (Euc d))).withDensity (fun y x =>
    ENNReal.ofReal (gaussianKernel d (reverseVariance t delta) (x-approxCenter f t delta y))*
    ENNReal.ofReal (Real.exp (physicalApproxPotential f t delta B y x)/
      physicalApproxNormalizer f t delta B y))

theorem physicalApproxKernel_apply {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) (y : Euc d) :
    physicalApproxKernel f t delta B y =
      (arcGaussian (approxCenter f t delta y) (reverseVariance t delta)).tilted
        (physicalApproxPotential f t delta B y) := by
  have hc := measurable_approxCenter hf t delta
  have hh := measurable_physicalApproxPotential hf t delta B
  have hZ := measurable_physicalApproxNormalizer hf t delta B
  have hgauss : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) x)) := by unfold gaussianKernel; fun_prop
  have hpdf : Measurable (fun p : Euc d × Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (p.2-approxCenter f t delta p.1))) :=
    hgauss.comp (measurable_snd.sub (hc.comp measurable_fst))
  have hweight := (hh.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  have hpdfy : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-approxCenter f t delta y))) :=
    hgauss.comp (measurable_id.sub measurable_const)
  have hweighty : Measurable (fun x : Euc d => ENNReal.ofReal
      (Real.exp (physicalApproxPotential f t delta B y x)/physicalApproxNormalizer f t delta B y)) :=
    ((hh.comp (show Measurable (fun x : Euc d => (y,x)) from
      measurable_const.prodMk measurable_id)).exp.div_const _).ennreal_ofReal
  rw [physicalApproxKernel,Kernel.withDensity_apply _ (hpdf.mul hweight)]
  change volume.withDensity ((fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-approxCenter f t delta y))) *
      (fun x => ENNReal.ofReal (Real.exp (physicalApproxPotential f t delta B y x)/
        physicalApproxNormalizer f t delta B y))) = _
  rw [withDensity_mul _ hpdfy hweighty,← arcGaussian_eq_density (reverseVariance_pos ht hd)]
  rfl

theorem physicalApproxKernel_isMarkov {f : Query d → Euc d} (hf : Measurable f)
    {t delta B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hB : 0 ≤ B) :
    IsMarkovKernel (physicalApproxKernel f t delta B) := by
  constructor
  intro y
  rw [physicalApproxKernel_apply hf ht hd B y]
  exact isProbabilityMeasure_tilted (integrable_exp_of_abs_bounded _
    ((measurable_physicalApproxPotential hf t delta B).comp (measurable_const.prodMk measurable_id))
    (physicalApproxPotential_bound hf t delta hB y))

/-- Exact transport of a literal tilt, with its actual normalizing integral. -/
theorem map_tilted_measurableEquiv {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (e : Ω ≃ᵐ Ξ) {h : Ω → ℝ} (hh : Measurable h) :
    (μ.tilted h).map e=(μ.map e).tilted (h ∘ e.symm) := by
  have hZ : (∫ x, Real.exp ((h ∘ e.symm) x) ∂μ.map e)=∫ x, Real.exp (h x) ∂μ := by
    rw [integral_map e.measurable.aemeasurable (hh.comp e.symm.measurable).exp.aestronglyMeasurable]
    simp only [Function.comp_apply,e.symm_apply_apply]
  ext s hs
  rw [Measure.map_apply e.measurable hs,tilted_apply' _ _ (e.measurable hs),tilted_apply' _ _ hs,
    setLIntegral_map hs (((hh.comp e.symm.measurable).exp.div_const _).ennreal_ofReal) e.measurable,hZ]
  simp only [Function.comp_apply,e.symm_apply_apply]

end DiffusionLower.Backup
