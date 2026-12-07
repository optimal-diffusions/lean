import SqrtDiffusion.Diffusion.BrownianVectorIncrement
import SqrtDiffusion.Diffusion.BrownianWeightedIncrements
import SqrtDiffusion.Diffusion.BrownianIncrementBounds

/-! # Genuine predictable increment L2 and full earlier-multiplier centering

Coordinate expansion is exact; it does not replace joint Gaussian freshness
or introduce a dimension factor into the eventual energy identity.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
variable (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
variable {s t : Icc a b} (hst : s≤t)
variable (theta : H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : Measurable[brownianHistoryFiltration hab s] theta)
variable (K : ℝ) (hK : 0≤K) (hbound : ∀ ω,‖theta ω‖≤K)

/-- Scalar predictable increment on the original labelled path space. -/
def brownianPredictableIncrement (s t : Icc a b)
    (theta : H × VectorPath a b ι → EuclideanSpace ℝ ι) (ω : H × VectorPath a b ι) : ℝ :=
  ⟪theta ω,brownianIncrement s t ω⟫

include hst htheta in
theorem measurable_brownianPredictableIncrement_at :
    Measurable[brownianHistoryFiltration hab t] (brownianPredictableIncrement s t theta) := by
  have ht : Measurable[brownianHistoryFiltration hab t] theta :=
    htheta.mono ((brownianHistoryFiltration hab).mono hst) le_rfl
  have hb : Measurable[brownianHistoryFiltration hab t] (brownianIncrement (H := H) (ι := ι) s t) :=
    (measurable_brownianValue_at hab le_rfl).sub (measurable_brownianValue_at hab hst)
  exact ht.inner hb

include htheta hK hbound in
theorem memLp_brownianPredictableIncrement_two :
    MemLp (brownianPredictableIncrement s t theta) 2 (μ.prod (vectorPathLaw hab ι)) := by
  have hB : MemLp (brownianIncrement (H := H) (ι := ι) s t) 2 (μ.prod (vectorPathLaw hab ι)) := by
    exact (memLp_brownianVectorIncrement_four (ι := ι) hab μ s t).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)
  have ht : Measurable theta := htheta.mono ((brownianHistoryFiltration hab).le s) le_rfl
  apply (hB.norm.const_mul K).mono (ht.inner (measurable_brownianIncrement s t)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [norm_mul,Real.norm_of_nonneg hK,Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbound ω) (norm_nonneg _))

omit [MeasurableSpace H] in
include hbound in
private theorem coordinate_bound (i : ι) (ω : H × VectorPath a b ι) : |theta ω i|≤K :=
  (show |theta ω i|≤‖theta ω‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (theta ω) i).trans (hbound ω)

include hst htheta hK hbound in
/-- Every earlier genuine L2 scalar multiplier has zero product mean. -/
theorem brownianHistory_predictable_crossTerm (C : H × VectorPath a b ι → ℝ)
    (hC : Measurable[brownianHistoryFiltration hab s] C)
    (hC2 : MemLp C 2 (μ.prod (vectorPathLaw hab ι))) :
    Integrable (fun ω => C ω*brownianPredictableIncrement s t theta ω) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,C ω*brownianPredictableIncrement s t theta ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  have hcoord (i : ι) : Measurable[brownianHistoryFiltration hab s] (fun ω => theta ω i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp htheta
  have hV (i : ι) : MemLp (fun ω => C ω*theta ω i) 2 (μ.prod (vectorPathLaw hab ι)) := by
    apply (hC2.norm.const_mul K).mono
      (hC2.aestronglyMeasurable.mul ((hcoord i).mono ((brownianHistoryFiltration hab).le s) le_rfl).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hK,abs_abs]
    exact (mul_le_mul_of_nonneg_left (coordinate_bound theta K hbound i ω) (abs_nonneg (C ω))).trans_eq (mul_comm _ _)
  have hcross (i : ι) := brownianHistory_crossTerm hab μ hst i (fun ω => C ω*theta ω i)
    (hC.mul (hcoord i)) (hV i)
  have he : (fun ω => C ω*brownianPredictableIncrement s t theta ω)=
      fun ω => ∑ i,(C ω*theta ω i)*brownianCoordinateIncrement s t i ω := by
    funext ω
    simp only [brownianPredictableIncrement,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [brownianIncrement,brownianCoordinateIncrement,brownianValue,PiLp.sub_apply]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hcross i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hcross i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hcross i).2)

end SqrtDiffusion.Diffusion
