import SqrtDiffusion.Diffusion.FilteredBrownianWeightedStep
import SqrtDiffusion.Diffusion.BrownianPredictableVariance

/-! Marginal Brownian moments and genuine independence from the specified past
on arbitrary filtered Brownian spaces. The marginal transport is used only for
functions of the driver; predictable coefficients remain on their original
probability space. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι
local instance : DecidableEq ι := Classical.decEq ι

/-- The full driver marginal law follows from initial zero and the restricted
future law at the initial time. -/
theorem IsFilteredBrownianPath.law (hB : IsFilteredBrownianPath hab F Q B) :
    Q.map B = vectorPathLaw hab ι := by
  let : IsProbabilityMeasure Q := hB.probability
  have hf := hB.future ⟨a,le_rfl,hab⟩ Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ,measure_univ,one_smul] at hf
  have he : (fun omega => vectorFuture le_rfl hab (B omega)) =ᵐ[Q] B := by
    filter_upwards [hB.initial] with omega hzero
    apply ContinuousMap.ext
    intro t
    change B omega t-B omega ⟨a,le_rfl,hab⟩ = B omega t
    rw [hzero,sub_zero]
  rw [Measure.map_congr he] at hf
  exact hf

/-- A driver-only observable may be transported to the existing canonical
unit-label Wiener carrier. This asserts no representation of other variables. -/
theorem IsFilteredBrownianPath.canonicalDriver_measurePreserving
    (hB : IsFilteredBrownianPath hab F Q B) :
    MeasurePreserving (fun omega => ((),B omega)) Q
      ((Measure.dirac ()).prod (vectorPathLaw hab ι)) := by
  let : IsProbabilityMeasure Q := hB.probability
  refine ⟨measurable_const.prodMk hB.measurable, ?_⟩
  rw [← hB.law]
  rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left hB.measurable]
  rfl

/-- Independence of each genuine past observable from the future path. -/
theorem IsFilteredBrownianPath.indepFun_future (hB : IsFilteredBrownianPath hab F Q B)
    {T : Type*} [MeasurableSpace T] (s : Icc a b) (C : Ω → T) (hC : Measurable[F s] C) :
    IndepFun C (fun omega => vectorFuture s.property.1 s.property.2 (B omega)) Q := by
  let : IsProbabilityMeasure Q := hB.probability
  have hf := hB.future s Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ,measure_univ,one_smul] at hf
  have hCa := hC.mono (F.le s) le_rfl
  have hfuture := (measurable_vectorFuture s.property.1 s.property.2).comp hB.measurable
  apply (indepFun_iff_map_prod_eq_prod_map_map hCa.aemeasurable hfuture.aemeasurable).mpr
  simp only [Function.comp_def]
  rw [hf]
  exact hB.joint_future_law s C hC

/-- Independence of any actual past observable from the next vector increment. -/
theorem IsFilteredBrownianPath.indepFun_increment (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) {T : Type*} [MeasurableSpace T]
    (C : Ω → T) (hC : Measurable[F s] C) :
    IndepFun C (fun omega => B omega t-B omega s) Q := by
  have hm : Measurable (fun w : VectorPath s.val b ι => w ⟨t.val,hst,t.property.2⟩) :=
    ContinuousMap.measurable_eval _
  exact (hB.indepFun_future s C hC).comp measurable_id hm

/-- The actual vector increment is in L2, including repeated times. -/
theorem IsFilteredBrownianPath.memLp_increment_two (hB : IsFilteredBrownianPath hab F Q B)
    (s t : Icc a b) : MemLp (fun omega => B omega t-B omega s) 2 Q := by
  have hm := (memLp_brownianVectorIncrement_four (ι := ι) hab (Measure.dirac ()) s t).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  exact hm.comp_measurePreserving hB.canonicalDriver_measurePreserving

/-- Each scalar coordinate has genuine second moments under the driver law. -/
theorem IsFilteredBrownianPath.memLp_coordinateIncrement_two (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) (i : ι) :
    MemLp (fun omega => B omega t i-B omega s i) 2 Q := by
  exact (memLp_brownianCoordinateIncrement_two hab (Measure.dirac ()) hst i).comp_measurePreserving
    hB.canonicalDriver_measurePreserving

/-- Exact coordinate covariance of an actual vector increment. -/
theorem IsFilteredBrownianPath.integral_coordinateIncrement_mul (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) (i j : ι) :
    (∫ omega,(B omega t i-B omega s i)*(B omega t j-B omega s j) ∂Q) =
      if i=j then t.val-s.val else 0 := by
  have hp := hB.canonicalDriver_measurePreserving
  have hm : Measurable (fun omega : Unit × VectorPath a b ι =>
      brownianCoordinateIncrement s t i omega*brownianCoordinateIncrement s t j omega) := by
    exact (measurable_brownianCoordinateIncrement s t i).mul (measurable_brownianCoordinateIncrement s t j)
  have he := (integral_map (μ := Q) hp.measurable.aemeasurable hm.aestronglyMeasurable).symm
  rw [hp.map_eq] at he
  exact he.trans (integral_brownianCoordinateIncrement_mul hab (Measure.dirac ()) hst i j)

/-- Exact centering of an actual scalar increment. -/
theorem IsFilteredBrownianPath.integral_coordinateIncrement (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) (i : ι) :
    (∫ omega,B omega t i-B omega s i ∂Q) = 0 := by
  have hp := hB.canonicalDriver_measurePreserving
  have he := (integral_map (μ := Q) hp.measurable.aemeasurable
    (measurable_brownianCoordinateIncrement (H := Unit) s t i).aestronglyMeasurable).symm
  rw [hp.map_eq] at he
  exact he.trans (integral_brownianCoordinateIncrement hab (Measure.dirac ()) hst i)

/-- Every integrable earlier scalar multiplier has zero product mean with an
actual later coordinate increment; product L1 follows from genuine independence. -/
theorem IsFilteredBrownianPath.coordinate_crossTerm (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) (i : ι) (C : Ω → ℝ)
    (hC : Measurable[F s] C) (hiC : Integrable C Q) :
    Integrable (fun omega => C omega*(B omega t i-B omega s i)) Q ∧
    (∫ omega,C omega*(B omega t i-B omega s i) ∂Q) = 0 := by
  let : IsProbabilityMeasure Q := hB.probability
  have heval : Measurable (fun v : E => v i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable
  have hind := (hB.indepFun_increment hst C hC).comp measurable_id heval
  have hi := (hB.memLp_coordinateIncrement_two hst i).integrable (by norm_num)
  have hprod := hind.integrable_mul hiC hi
  have hmean := hind.integral_mul_eq_mul_integral hiC.aestronglyMeasurable hi.aestronglyMeasurable
  simp only [Function.comp_def,id_eq,Pi.mul_apply,PiLp.sub_apply] at hprod hmean
  rw [hB.integral_coordinateIncrement hst i,mul_zero] at hmean
  exact ⟨hprod,hmean⟩

/-- Genuine conditional covariance against every integrable earlier multiplier. -/
theorem IsFilteredBrownianPath.quadratic_crossTerm (hB : IsFilteredBrownianPath hab F Q B)
    {s t : Icc a b} (hst : s ≤ t) (i j : ι) (C : Ω → ℝ)
    (hC : Measurable[F s] C) (hiC : Integrable C Q) :
    Integrable (fun omega => C omega*(B omega t i-B omega s i)*(B omega t j-B omega s j)) Q ∧
    (∫ omega,C omega*(B omega t i-B omega s i)*(B omega t j-B omega s j) ∂Q) =
      (∫ omega,C omega ∂Q)*(if i=j then t.val-s.val else 0) := by
  have heval : Measurable (fun v : E => v i*v j) :=
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).mul
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) j).measurable
  have hind := (hB.indepFun_increment hst C hC).comp measurable_id heval
  have hi := (hB.memLp_coordinateIncrement_two hst i).integrable_mul
    (hB.memLp_coordinateIncrement_two hst j)
  have hprod := hind.integrable_mul hiC hi
  have hmean := hind.integral_mul_eq_mul_integral hiC.aestronglyMeasurable hi.aestronglyMeasurable
  simp only [Function.comp_def,id_eq,Pi.mul_apply,PiLp.sub_apply] at hprod hmean
  rw [hB.integral_coordinateIncrement_mul hst i j] at hmean
  change Integrable (fun omega => C omega*((B omega t i-B omega s i)*
    (B omega t j-B omega s j))) Q at hprod
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using hprod
  · simpa only [Pi.mul_apply,mul_assoc] using hmean

end SqrtDiffusion.Diffusion
