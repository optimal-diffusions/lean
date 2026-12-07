import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Channel

lemma gaussianPi_eq_withDensity (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))
    ∂((Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (Set.univ.pi s))) = _
  rw [Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm)
    · intro i _
      exact integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x)
  · exact Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).restrict)
  · exact Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)))

lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e =
      (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  simpa only [MeasurableEquiv.symm_apply_apply] using
    (setLIntegral_map (μ := μ) (g := e) (f := fun y => f (e.symm y))
      hs (hf.comp e.symm.measurable) e.measurable).symm

lemma stdGaussian_eq_withDensity (ι : Type*) [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun z =>
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι *
          Real.exp (-‖z‖ ^ 2 / 2))) := by
  classical
  rw [← map_pi_eq_stdGaussian, gaussianPi_eq_withDensity]
  change ((volume : Measure (ι → ℝ)).withDensity _).map (MeasurableEquiv.toLp 2 (ι → ℝ)) = _
  rw [map_withDensity_equiv _ _ _ (by fun_prop)]
  rw [show (volume : Measure (ι → ℝ)).map (MeasurableEquiv.toLp 2 (ι → ℝ)) = volume from
    (PiLp.volume_preserving_toLp ι).map_eq]
  congr 1
  funext z
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rfl

noncomputable def signalShear (ι : Type*) [Fintype ι] (a : ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  toFun p := (p.1, a • p.1 + p.2)
  invFun p := (p.1, p.2 - a • p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (p.1, a • p.1 + p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (p.1, p.2 - a • p.1))
    fun_prop

lemma measurePreserving_signalShear (ι : Type*) [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (a : ℝ) :
    MeasurePreserving (signalShear ι a) (μ.prod volume) (μ.prod volume) := by
  exact (MeasurePreserving.id μ).skew_product (by fun_prop)
    (Filter.Eventually.of_forall (fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self (a • x)))

lemma signal_joint_eq_withDensity (ι : Type*) [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (a : ℝ) :
    (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
      (fun p => (p.1, a • p.1 + p.2)) =
    (μ.prod (volume : Measure (EuclideanSpace ℝ ι))).withDensity (fun p =>
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι *
        Real.exp (-‖p.2 - a • p.1‖ ^ 2 / 2))) := by
  rw [stdGaussian_eq_withDensity, prod_withDensity_right (by fun_prop)]
  change ((μ.prod volume).withDensity _).map (signalShear ι a) = _
  rw [map_withDensity_equiv _ _ _ (by fun_prop),
    (measurePreserving_signalShear ι μ a).map_eq]
  rfl

end SqrtDiffusion.Channel
