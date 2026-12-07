import SqrtDiffusion.Diffusion.GaussianIncrementMoments
import Mathlib.Algebra.Order.Chebyshev

/-! # Dimension-explicit genuine fourth moments of actual vector increments -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def brownianVectorIncrement (s t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  brownianValue t ω-brownianValue s ω

theorem measurable_brownianVectorIncrement (s t : Icc a b) :
    Measurable (brownianVectorIncrement (H := H) (ι := ι) s t) := by
  exact ((ContinuousMap.measurable_eval t).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval s).comp measurable_snd)

theorem memLp_brownianValue_four (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (t : Icc a b) : MemLp (brownianValue t) 4 (μ.prod (vectorPathLaw hab ι)) := by
  apply ((memLp_vectorPath_four (ι := ι) hab).comp_snd μ).mono
    (((ContinuousMap.measurable_eval t).comp measurable_snd).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun ω => ContinuousMap.norm_coe_le_norm ω.2 t)

theorem memLp_brownianVectorIncrement_four (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) :
    MemLp (brownianVectorIncrement s t) 4 (μ.prod (vectorPathLaw hab ι)) :=
  (memLp_brownianValue_four hab μ t).sub (memLp_brownianValue_four hab μ s)

omit [MeasurableSpace H] in
theorem brownianVectorIncrement_norm_four_le (s t : Icc a b) (ω : H × VectorPath a b ι) :
    ‖brownianVectorIncrement s t ω‖^4≤(Fintype.card ι:ℝ)*∑ i,(brownianCoordinateIncrement s t i ω)^4 := by
  classical
  have he : ‖brownianVectorIncrement s t ω‖^2=∑ i,(brownianCoordinateIncrement s t i ω)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    simp [brownianVectorIncrement,brownianCoordinateIncrement,Real.norm_eq_abs]
  rw [show ‖brownianVectorIncrement s t ω‖^4=(‖brownianVectorIncrement s t ω‖^2)^2 by ring,he]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (brownianCoordinateIncrement s t i ω)^2)
  have hp (i : ι) : ((brownianCoordinateIncrement s t i ω)^2)^2=(brownianCoordinateIncrement s t i ω)^4 := by ring
  simpa only [Finset.card_univ,hp] using hcs

theorem integral_brownianVectorIncrement_norm_four_le (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) :
    (∫ ω,‖brownianVectorIncrement s t ω‖^4 ∂μ.prod (vectorPathLaw hab ι))≤
      3*(Fintype.card ι:ℝ)^2*(t.val-s.val)^2 := by
  classical
  have hi (i : ι) : Integrable (fun ω : H × VectorPath a b ι => (brownianCoordinateIncrement s t i ω)^4)
      (μ.prod (vectorPathLaw hab ι)) := by
    simpa only [Real.norm_eq_abs,show ∀ z : ℝ,|z|^4=z^4 from fun z => by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]] using
      (memLp_brownianCoordinateIncrement_four hab μ hst i).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  calc
    _ ≤ ∫ ω : H × VectorPath a b ι,(Fintype.card ι:ℝ)*∑ i,(brownianCoordinateIncrement s t i ω)^4
        ∂μ.prod (vectorPathLaw hab ι) :=
      integral_mono ((memLp_brownianVectorIncrement_four hab μ s t).integrable_norm_pow (by norm_num))
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) (brownianVectorIncrement_norm_four_le s t)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
      simp only [integral_brownianCoordinateIncrement_four hab μ hst,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

end SqrtDiffusion.Diffusion
