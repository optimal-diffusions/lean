import DiffusionLower.Backup.ForwardMoment
import Mathlib.Probability.Kernel.WithDensity

/-!
# The literal reverse row of the Gaussian forward pair

Source: CCDR26 equation (4) and Appendix F, in physical-variance coordinates.
The exact Gaussian product identity, normalized density, kernel, and actual
disintegration contract were independently reviewed by `backup_reuse` and
released by the coordinator on 2026-10-17. No normalization or reverse-law
identity is a supplied assumption.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup

variable {d : ℕ}

def reverseVariance (t delta : ℝ) : ℝ := t*delta/(t+delta)

def reverseBridgeMean (t delta : ℝ) (y z : Euc d) : Euc d :=
  (delta/(t+delta)) • z + (t/(t+delta)) • y

theorem reverseVariance_pos {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    0 < reverseVariance t delta := div_pos (mul_pos ht hd) (add_pos ht hd)

/-- Completing the square retains every Gaussian normalization factor. -/
theorem gaussian_two_time_product {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (x y z : Euc d) :
    gaussianKernel d t (x-z)*gaussianKernel d delta (y-x) =
      gaussianKernel d (t+delta) (y-z)*
        gaussianKernel d (reverseVariance t delta) (x-reverseBridgeMean t delta y z) := by
  have hT := add_pos ht hd
  have hv := reverseVariance_pos ht hd
  have hnorm : ‖x-z‖^2/(2*t)+‖y-x‖^2/(2*delta) =
      ‖y-z‖^2/(2*(t+delta))+
        ‖x-reverseBridgeMean t delta y z‖^2/(2*reverseVariance t delta) := by
    unfold reverseBridgeMean reverseVariance
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y x,real_inner_comm z x,real_inner_comm z y]
    field_simp
    ring
  have hc : (2*Real.pi*t)^(-(d:ℝ)/2)*(2*Real.pi*delta)^(-(d:ℝ)/2) =
      (2*Real.pi*(t+delta))^(-(d:ℝ)/2)*
        (2*Real.pi*reverseVariance t delta)^(-(d:ℝ)/2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    unfold reverseVariance
    field_simp
  unfold gaussianKernel
  conv_lhs => rw [mul_mul_mul_comm,← Real.exp_add]
  conv_rhs => rw [mul_mul_mul_comm,← Real.exp_add]
  rw [hc]
  congr 2
  simp only [neg_div]
  linarith

theorem lintegral_gaussianKernel_one {t : ℝ} (ht : 0 < t) (m : Euc d) :
    (∫⁻ x, ENNReal.ofReal (gaussianKernel d t (x-m)) ∂volume) = 1 := by
  have := isProbabilityMeasure_smoothed (Measure.dirac m) t
  have h := congrArg (fun μ : Measure (Euc d) => μ Set.univ)
    (Ambiguity.smoothed_dirac_eq_withDensity ht m)
  simpa only [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    using h.symm

/-- The actual Gaussian convolution normalizer, at every observation point. -/
theorem lintegral_smoothed_gaussian (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    (∫⁻ x, ENNReal.ofReal (smoothedDensity π t x)*
      ENNReal.ofReal (gaussianKernel d delta (y-x)) ∂volume) =
      ENNReal.ofReal (smoothedDensity π (t+delta) y) := by
  calc
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (gaussianKernel d t (x-z))*
        ENNReal.ofReal (gaussianKernel d delta (y-x)) ∂π ∂volume := by
      apply lintegral_congr
      intro x
      rw [Dense.PhysicalChannel.ofReal_smoothedDensity π ht x,
        lintegral_mul_const _ (by unfold gaussianKernel; fun_prop)]
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (gaussianKernel d t (x-z))*
        ENNReal.ofReal (gaussianKernel d delta (y-x)) ∂volume ∂π :=
      lintegral_lintegral_swap (by unfold gaussianKernel; fun_prop)
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (gaussianKernel d (t+delta) (y-z))*
        ENNReal.ofReal (gaussianKernel d (reverseVariance t delta)
          (x-reverseBridgeMean t delta y z)) ∂volume ∂π := by
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_mul (gaussianKernel_pos ht _).le,
        gaussian_two_time_product ht hd,
        ENNReal.ofReal_mul (gaussianKernel_pos (add_pos ht hd) _).le]
    _ = _ := by
      rw [Dense.PhysicalChannel.ofReal_smoothedDensity π (add_pos ht hd) y]
      apply lintegral_congr
      intro z
      rw [lintegral_const_mul (ENNReal.ofReal (gaussianKernel d (t+delta) (y-z)))
        (f := fun x : Euc d => ENNReal.ofReal (gaussianKernel d (reverseVariance t delta)
          (x-reverseBridgeMean t delta y z))) (by unfold gaussianKernel; fun_prop),
        lintegral_gaussianKernel_one (reverseVariance_pos ht hd),mul_one]

def reverseDensity (π : Measure (Euc d)) (t delta : ℝ) (y x : Euc d) : ℝ :=
  smoothedDensity π t x*gaussianKernel d delta (y-x)/smoothedDensity π (t+delta) y

theorem reverseDensity_pos (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y x : Euc d) :
    0 < reverseDensity π t delta y x := by
  unfold reverseDensity
  exact div_pos (mul_pos (Dense.PhysicalChannel.smoothedDensity_pos π ht x)
    (gaussianKernel_pos hd _)) (Dense.PhysicalChannel.smoothedDensity_pos π (add_pos ht hd) y)

theorem measurable_reverseDensity (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) : Measurable (Function.uncurry (reverseDensity π t delta)) := by
  have hm₀ := (Dense.PhysicalChannel.measurable_smoothedDensity π).comp
    (show Measurable (fun p : Euc d × Euc d => (t,p.2)) by fun_prop)
  have hm₁ := (Dense.PhysicalChannel.measurable_smoothedDensity π).comp
    (show Measurable (fun p : Euc d × Euc d => (t+delta,p.1)) by fun_prop)
  have hg : Measurable (fun p : Euc d × Euc d => gaussianKernel d delta (p.1-p.2)) := by
    unfold gaussianKernel
    fun_prop
  exact (hm₀.mul hg).div hm₁

theorem lintegral_reverseDensity_one (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    (∫⁻ x, ENNReal.ofReal (reverseDensity π t delta y x) ∂volume) = 1 := by
  have hden := Dense.PhysicalChannel.smoothedDensity_pos π (add_pos ht hd) y
  simp_rw [reverseDensity,ENNReal.ofReal_div_of_pos hden,
    ENNReal.ofReal_mul (Dense.PhysicalChannel.smoothedDensity_pos π ht _).le,div_eq_mul_inv]
  rw [lintegral_mul_const _ (by
    have hm := (Dense.PhysicalChannel.measurable_smoothedDensity π).comp
      (show Measurable (fun x : Euc d => (t,x)) by fun_prop)
    exact hm.ennreal_ofReal.mul (by unfold gaussianKernel; fun_prop)),
    lintegral_smoothed_gaussian π ht hd,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]

def reverseKernel (π : Measure (Euc d)) (t delta : ℝ) : Kernel (Euc d) (Euc d) :=
  (Kernel.const (Euc d) (volume : Measure (Euc d))).withDensity
    (fun y x => ENNReal.ofReal (reverseDensity π t delta y x))

theorem reverseKernel_apply (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) (y : Euc d) :
    reverseKernel π t delta y = volume.withDensity
      (fun x => ENNReal.ofReal (reverseDensity π t delta y x)) := by
  rw [reverseKernel,Kernel.withDensity_apply _ (measurable_reverseDensity π t delta).ennreal_ofReal]
  rfl

theorem reverseKernel_isMarkov (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) : IsMarkovKernel (reverseKernel π t delta) := by
  constructor
  intro y
  rw [reverseKernel_apply]
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_reverseDensity_one π ht hd y

theorem lintegral_gaussian_shift {v : ℝ} (hv : 0 < v) (m : Euc d)
    (f : Euc d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g, f (m+Real.sqrt v • g) ∂stdGaussian (Euc d)) =
      ∫⁻ x, ENNReal.ofReal (gaussianKernel d v (x-m))*f x ∂volume := by
  calc
    _ = ∫⁻ x, f x ∂smoothed (Measure.dirac m) v := by
      rw [smoothed_dirac,lintegral_map hf (by fun_prop)]
    _ = _ := by
      rw [Ambiguity.smoothed_dirac_eq_withDensity hv m,
        lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianKernel; fun_prop) hf]
      rfl

def reversePairDensity (π : Measure (Euc d)) (t delta : ℝ) (p : Euc d × Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (smoothedDensity π t p.2)*ENNReal.ofReal (gaussianKernel d delta (p.1-p.2))

theorem measurable_reversePairDensity (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) : Measurable (reversePairDensity π t delta) := by
  have hm := (Dense.PhysicalChannel.measurable_smoothedDensity π).comp
    (show Measurable (fun p : Euc d × Euc d => (t,p.2)) by fun_prop)
  exact hm.ennreal_ofReal.mul (by unfold gaussianKernel; fun_prop)

/-- The reversed genuine forward pair has the literal joint Gaussian-convolution density. -/
theorem forwardPairLaw_swap_density (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    (forwardPairLaw π t delta).map Prod.swap =
      ((volume : Measure (Euc d)).prod volume).withDensity (reversePairDensity π t delta) := by
  let := isProbabilityMeasure_smoothed π t
  have hq : Measurable (fun x : Euc d => ENNReal.ofReal (smoothedDensity π t x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity π).comp
      (show Measurable (fun x : Euc d => (t,x)) by fun_prop)).ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun p : Euc d × Euc d =>
      ENNReal.ofReal (gaussianKernel d delta (p.2-p.1))*f (p.2,p.1)) := by
    have hgauss : Measurable (fun p : Euc d × Euc d =>
        ENNReal.ofReal (gaussianKernel d delta (p.2-p.1))) := by
      unfold gaussianKernel
      fun_prop
    exact hgauss.mul (hf.comp measurable_swap)
  calc
    _ = ∫⁻ x, ∫⁻ g, f (x+Real.sqrt delta • g,x) ∂stdGaussian (Euc d) ∂smoothed π t := by
      rw [lintegral_map hf measurable_swap,forwardPairLaw_eq,
        lintegral_map (f := fun p : Euc d × Euc d => f p.swap)
          (hf.comp measurable_swap) (by fun_prop)]
      change (∫⁻ p, f (p.1+Real.sqrt delta • p.2,p.1)
        ∂(smoothed π t).prod (stdGaussian (Euc d))) = _
      exact lintegral_prod _ (hf.comp (show Measurable
        (fun p : Euc d × Euc d => (p.1+Real.sqrt delta • p.2,p.1)) by fun_prop)).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussianKernel d delta (y-x))*f (y,x)
        ∂volume ∂smoothed π t := by
      apply lintegral_congr
      intro x
      exact lintegral_gaussian_shift hd x (fun y => f (y,x)) (hf.comp (by fun_prop))
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (smoothedDensity π t x)*
        (ENNReal.ofReal (gaussianKernel d delta (y-x))*f (y,x)) ∂volume ∂volume := by
      rw [Dense.PhysicalChannel.smoothed_eq_withDensity π ht,
        lintegral_withDensity_eq_lintegral_mul _ hq]
      · apply lintegral_congr
        intro x
        rw [lintegral_const_mul _ (f := fun y : Euc d =>
          ENNReal.ofReal (gaussianKernel d delta (y-x))*f (y,x)) (by unfold gaussianKernel; fun_prop)]
        rfl
      · exact hg.lintegral_prod_right'
    _ = ∫⁻ y, ∫⁻ x, reversePairDensity π t delta (y,x)*f (y,x) ∂volume ∂volume := by
      simp only [reversePairDensity,mul_assoc]
      exact lintegral_lintegral_swap ((hq.comp measurable_fst).mul hg).aemeasurable
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_reversePairDensity π t delta) hf,
        lintegral_prod _ ((measurable_reversePairDensity π t delta).mul hf).aemeasurable]
      rfl

/-- Exact reverse disintegration of the actual forward Gaussian experiment. -/
theorem reverseKernel_disintegration (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    smoothed π (t+delta) ⊗ₘ reverseKernel π t delta =
      (forwardPairLaw π t delta).map Prod.swap := by
  let := reverseKernel_isMarkov π ht hd
  have hq : Measurable (fun x : Euc d => ENNReal.ofReal (smoothedDensity π (t+delta) x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity π).comp
      (show Measurable (fun x : Euc d => (t+delta,x)) by fun_prop)).ennreal_ofReal
  have hr := (measurable_reverseDensity π t delta).ennreal_ofReal
  have hsf : IsSFiniteKernel
      ((Kernel.const (Euc d) (volume : Measure (Euc d))).withDensity
        (fun y x => ENNReal.ofReal (reverseDensity π t delta y x))) := by
    change IsSFiniteKernel (reverseKernel π t delta)
    infer_instance
  let := hsf
  rw [forwardPairLaw_swap_density π ht hd,
    Dense.PhysicalChannel.smoothed_eq_withDensity π (add_pos ht hd),reverseKernel,
    Measure.withDensity_compProd_withDensity hq hr,Measure.compProd_const]
  congr 1
  funext p
  unfold reversePairDensity reverseDensity
  rw [← ENNReal.ofReal_mul (Dense.PhysicalChannel.smoothedDensity_pos π (add_pos ht hd) p.1).le,
    ← ENNReal.ofReal_mul (Dense.PhysicalChannel.smoothedDensity_pos π ht p.2).le]
  congr 1
  field_simp [(Dense.PhysicalChannel.smoothedDensity_pos π (add_pos ht hd) p.1).ne']

end DiffusionLower.Backup
