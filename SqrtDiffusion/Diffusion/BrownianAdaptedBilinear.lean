import SqrtDiffusion.Diffusion.BrownianWeightedIncrements
import SqrtDiffusion.Diffusion.BrownianIncrementBounds

/-! # Linear and bilinear earlier-adapted Brownian increment expectations -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

private theorem linearMap_coordinates (A : E →L[ℝ] ℝ) (v : E) :
    A v=∑ i,v i*A (EuclideanSpace.basisFun ι ℝ i) := by
  symm
  calc
    _ = A (∑ i,(EuclideanSpace.basisFun ι ℝ).repr v i • EuclideanSpace.basisFun ι ℝ i) := by
      simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,smul_eq_mul]
    _ = _ := by rw [(EuclideanSpace.basisFun ι ℝ).sum_repr v]

private theorem bilinearMap_coordinates (A : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    A v v=∑ j,∑ i,v i*v j*A (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) := by
  rw [linearMap_coordinates (A v) v]
  apply Finset.sum_congr rfl
  intro j _
  have he : A v (EuclideanSpace.basisFun ι ℝ j)=
      ∑ i,v i*A (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) :=
    linearMap_coordinates (A.flip (EuclideanSpace.basisFun ι ℝ j)) v
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem brownianHistory_linearMap (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t)
    (A : H × VectorPath a b ι → E →L[ℝ] ℝ)
    (hA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ} (hbound : ∀ ω,‖A ω‖≤M) :
    Integrable (fun ω => A ω (brownianVectorIncrement s t ω)) (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,A ω (brownianVectorIncrement s t ω) ∂μ.prod (vectorPathLaw hab ι))=0 := by
  classical
  let C (i : ι) (ω : H × VectorPath a b ι) := A ω (EuclideanSpace.basisFun ι ℝ i)
  have hC (i : ι) : Measurable[brownianHistoryFiltration hab s] (C i) :=
    (show Continuous (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.basisFun ι ℝ i)) by fun_prop).measurable.comp hA
  have hCm (i : ι) : Measurable (C i) := (hC i).mono ((brownianHistoryFiltration hab).le s) (le_refl _)
  have hCb (i : ι) (ω : H × VectorPath a b ι) : ‖C i ω‖≤M :=
    ((A ω).unit_le_opNorm _ ((EuclideanSpace.basisFun ι ℝ).norm_eq_one i).le).trans (hbound ω)
  have hCi (i : ι) := brownianHistory_crossTerm hab μ hst i (C i) (hC i)
    (MemLp.of_bound (hCm i).aestronglyMeasurable M (Filter.Eventually.of_forall (hCb i)))
  have he : (fun ω : H × VectorPath a b ι => A ω (brownianVectorIncrement s t ω))=
      fun ω => ∑ i,C i ω*brownianCoordinateIncrement s t i ω := by
    funext ω
    rw [linearMap_coordinates]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [he]
  exact ⟨integrable_finsetSum _ (fun i _ => (hCi i).1),by rw [integral_finsetSum _ (fun i _ => (hCi i).1)]; simp only [(hCi _).2,Finset.sum_const_zero]⟩

theorem brownianHistory_bilinearMap (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t)
    (A : H × VectorPath a b ι → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ} (hbound : ∀ ω,‖A ω‖≤M) :
    Integrable (fun ω => A ω (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω))
      (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,A ω (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω)
        ∂μ.prod (vectorPathLaw hab ι))=
        (t.val-s.val)*(∫ ω,∑ i,A ω (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)
          ∂μ.prod (vectorPathLaw hab ι)) := by
  classical
  let C (i j : ι) (ω : H × VectorPath a b ι) := A ω (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)
  have hC (i j : ι) : Measurable[brownianHistoryFiltration hab s] (C i j) :=
    (show Continuous (fun T : E →L[ℝ] E →L[ℝ] ℝ => T (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ j)) by fun_prop).measurable.comp hA
  have hCm (i j : ι) : Measurable (C i j) := (hC i j).mono ((brownianHistoryFiltration hab).le s) (le_refl _)
  have hCb (i j : ι) (ω : H × VectorPath a b ι) : |C i j ω|≤M := by
    rw [← Real.norm_eq_abs]
    exact (((A ω _).unit_le_opNorm _ ((EuclideanSpace.basisFun ι ℝ).norm_eq_one j).le).trans
      ((A ω).unit_le_opNorm _ ((EuclideanSpace.basisFun ι ℝ).norm_eq_one i).le)).trans (hbound ω)
  have hCi (i j : ι) := brownianHistory_quadratic_crossTerm hab μ hst i j (C i j) (hC i j) (hCb i j)
  have hCint (i j : ι) : Integrable (C i j) (μ.prod (vectorPathLaw hab ι)) :=
    (MemLp.of_bound (p := 2) (hCm i j).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hCb i j ω))).integrable (by norm_num)
  have he : (fun ω : H × VectorPath a b ι => A ω (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω))=
      fun ω => ∑ j,∑ i,C i j ω*brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω := by
    funext ω
    rw [bilinearMap_coordinates]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [C,brownianVectorIncrement,brownianCoordinateIncrement,brownianValue]
    simp only [PiLp.sub_apply]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => (hCi i j).1)),?_⟩
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => (hCi i j).1))]
  simp_rw [integral_finsetSum _ (fun i _ => (hCi i _).1),(hCi _ _).2]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [integral_finsetSum _ (fun i _ => hCint i i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end SqrtDiffusion.Diffusion
