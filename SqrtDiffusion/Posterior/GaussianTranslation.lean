import SqrtDiffusion.Posterior.GaussianTranslationDensity
import SqrtDiffusion.Posterior.GaussianNormalization

/-! # Actual Gaussian translation and Lᵖ transfer -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Positive p-th root of the actual Gaussian translation likelihood. -/
def gaussianTranslationRoot (h : EuclideanSpace ℝ ι) (p : ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp ((⟪h, g⟫ - ‖h‖ ^ 2 / 2) / p)

theorem gaussianTranslationRoot_memLp_norm (h : EuclideanSpace ℝ ι) (p : ℝ) (hp : 0 < p) :
    MemLp (gaussianTranslationRoot h p) (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianTranslationRoot h p) (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) =
        ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / (2 * p))) := by
  have hq : 0 < 2 * p := by linarith
  have heq (g : EuclideanSpace ℝ ι) : ‖gaussianTranslationRoot h p g‖ ^ (2 * p) =
      Real.exp (-‖h‖ ^ 2) * Real.exp (2 * ⟪h, g⟫) := by
    unfold gaussianTranslationRoot
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hi : Integrable (fun g => ‖gaussianTranslationRoot h p g‖ ^ (2 * p))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simp_rw [heq]
    exact (integrable_exp_inner_stdGaussian h 2).const_mul _
  have hm : MemLp (gaussianTranslationRoot h p) (ENNReal.ofReal (2 * p))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (integrable_norm_rpow_iff (by unfold gaussianTranslationRoot; fun_prop)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq.le] using hi
  refine ⟨hm, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq.le]
  simp_rw [heq]
  rw [integral_const_mul, integral_exp_inner_stdGaussian, ← Real.exp_add, ← Real.exp_mul]
  congr 1
  field_simp
  ring_nf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Change of density gives exactly the norm of the p-th-root weighted field. -/
theorem eLpNorm_gaussianTranslation_withDensity (h : EuclideanSpace ℝ ι) (p : ℝ) (hp : 0 < p)
    (f : EuclideanSpace ℝ ι → F)
    (hf : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ ι))) :
    eLpNorm f (ENNReal.ofReal p)
        ((stdGaussian (EuclideanSpace ℝ ι)).withDensity
          (fun g => ENNReal.ofReal (gaussianExponential 1 g h))) =
      eLpNorm (gaussianTranslationRoot h p • f) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hfac : AEStronglyMeasurable f ((stdGaussian (EuclideanSpace ℝ ι)).withDensity
      (fun g => ENNReal.ofReal (gaussianExponential 1 g h))) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hr : AEStronglyMeasurable (gaussianTranslationRoot h p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by unfold gaussianTranslationRoot; fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) (by simp) hfac,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) (by simp) (hr.smul hf)]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (by unfold gaussianExponential; fun_prop) (hf.enorm.pow_const _)]
  apply lintegral_congr
  intro g
  simp only [ENNReal.toReal_ofReal hp.le]
  change ENNReal.ofReal (gaussianExponential 1 g h) * ‖f g‖ₑ ^ p =
    ‖gaussianTranslationRoot h p g • f g‖ₑ ^ p
  rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have heq : ‖gaussianTranslationRoot h p g‖ₑ ^ p = ENNReal.ofReal (gaussianExponential 1 g h) := by
    rw [Real.enorm_eq_ofReal (by unfold gaussianTranslationRoot; positivity),
      ENNReal.ofReal_rpow_of_pos (by unfold gaussianTranslationRoot; positivity)]
    unfold gaussianTranslationRoot gaussianExponential
    rw [← Real.exp_mul]
    simp only [one_mul, one_pow]
    congr 2
    field_simp
  rw [heq, mul_comm]

/-- Hölder transfers any actual Gaussian L²ᵖ field through translation, with
its exact exponential factor and genuine Lᵖ membership. -/
theorem gaussianTranslation_memLp_bound (h : EuclideanSpace ℝ ι) (p : ℝ) (hp : 0 < p)
    {f : EuclideanSpace ℝ ι → F}
    (hf : MemLp f (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι))) :
    MemLp (fun g => f (h + g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => f (h + g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / (2 * p))) *
          eLpNorm f (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hr := gaussianTranslationRoot_memLp_norm h p hp
  have : (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 2 * p),
      ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hfmap : AEStronglyMeasurable f
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun g => h + g)) :=
    hf.aestronglyMeasurable.mono_ac (map_add_stdGaussian_absolutelyContinuous h)
  have hbound : eLpNorm (fun g => f (h + g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (‖h‖ ^ 2 / (2 * p))) *
        eLpNorm f (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    calc
      _ = eLpNorm f (ENNReal.ofReal p)
          ((stdGaussian (EuclideanSpace ℝ ι)).map (fun g => h + g)) :=
        (eLpNorm_map_measure hfmap (by fun_prop)).symm
      _ = eLpNorm (gaussianTranslationRoot h p • f) (ENNReal.ofReal p)
          (stdGaussian (EuclideanSpace ℝ ι)) := by
        rw [map_add_stdGaussian_eq_withDensity,
          eLpNorm_gaussianTranslation_withDensity h p hp f hf.aestronglyMeasurable]
      _ ≤ eLpNorm (gaussianTranslationRoot h p) (ENNReal.ofReal (2 * p))
          (stdGaussian (EuclideanSpace ℝ ι)) * eLpNorm f (ENNReal.ofReal (2 * p))
            (stdGaussian (EuclideanSpace ℝ ι)) :=
        eLpNorm_smul_le_mul_eLpNorm hr.1.aestronglyMeasurable hf.aestronglyMeasurable
      _ = _ := by rw [hr.2]
  refine ⟨?_, hbound⟩
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

end SqrtDiffusion.Posterior
