import SqrtDiffusion.Diffusion.BrownianPredictableMoments

/-! # Exact dimension-free energy of one actual predictable vector increment

The full Gaussian covariance gives exact diagonal cancellation. No dimension
factor, assumed variance identity or post-conditioning independence is used.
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
include hst htheta hK hbound

theorem integral_brownianPredictableIncrement_sq :
    (∫ ω,(brownianPredictableIncrement s t theta ω)^2 ∂μ.prod (vectorPathLaw hab ι))=
      (t.val-s.val)*(∫ ω,‖theta ω‖^2 ∂μ.prod (vectorPathLaw hab ι)) := by
  classical
  have hc (i : ι) (ω : H × VectorPath a b ι) : |theta ω i|≤K :=
    (show |theta ω i|≤‖theta ω‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (theta ω) i).trans (hbound ω)
  have hcoord (i : ι) : Measurable[brownianHistoryFiltration hab s] (fun ω => theta ω i) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp htheta
  have hi (i : ι) : Integrable (fun ω => (theta ω i)^2) (μ.prod (vectorPathLaw hab ι)) := by
    have hm : AEStronglyMeasurable (fun ω => theta ω i) (μ.prod (vectorPathLaw hab ι)) :=
      ((hcoord i).mono ((brownianHistoryFiltration hab).le s) le_rfl).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).mp (MemLp.of_bound hm K
      (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hc i ω)))
  have hcross (i j : ι) := brownianHistory_quadratic_crossTerm hab μ hst i j
    (fun ω => theta ω i*theta ω j) ((hcoord i).mul (hcoord j))
    (M := K^2) (fun ω => by rw [abs_mul,pow_two]; exact mul_le_mul (hc i ω) (hc j ω) (abs_nonneg _) hK)
  have he (ω : H × VectorPath a b ι) : (brownianPredictableIncrement s t theta ω)^2=
      ∑ i,∑ j,(theta ω i*theta ω j)*brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω := by
    have hin : brownianPredictableIncrement s t theta ω=
        ∑ i,theta ω i*brownianCoordinateIncrement s t i ω := by
      simp only [brownianPredictableIncrement,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      simp only [brownianIncrement,brownianCoordinateIncrement,brownianValue,PiLp.sub_apply]
      ring
    rw [hin,pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∫ ω,∑ i,∑ j,(theta ω i*theta ω j)*brownianCoordinateIncrement s t i ω*
          brownianCoordinateIncrement s t j ω ∂μ.prod (vectorPathLaw hab ι) := by simp_rw [he]
    _ = ∑ i,∑ j,∫ ω,(theta ω i*theta ω j)*brownianCoordinateIncrement s t i ω*
          brownianCoordinateIncrement s t j ω ∂μ.prod (vectorPathLaw hab ι) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hcross i j).1))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => (hcross i j).1)
    _ = ∑ i,∑ j,(∫ ω,theta ω i*theta ω j ∂μ.prod (vectorPathLaw hab ι))*
          (if i=j then t.val-s.val else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (hcross i j).2
    _ = ∑ i,(∫ ω,(theta ω i)^2 ∂μ.prod (vectorPathLaw hab ι))*(t.val-s.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [ite_true,pow_two]
      · intro j _ hji
        rw [ite_eq_right (Ne.symm hji),mul_zero]
      · simp
    _ = _ := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [integral_finsetSum _ (fun i _ => hi i),←Finset.sum_mul]
      ring

end SqrtDiffusion.Diffusion
