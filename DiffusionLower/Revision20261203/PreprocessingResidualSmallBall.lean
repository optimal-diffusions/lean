import DiffusionLower.Revision20261203.PreprocessingGaussianMarginal
import DiffusionLower.Revision20261203.PreprocessingSmallBall

/-! Actual high-rank Gaussian small ball, uniformly in arbitrary posterior
mean and arbitrary decoded estimator. No Gaussian concentration theorem
is assumed: a sufficiently nondegenerate principal marginal suffices. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix Real
open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin m)

theorem actual_residual_small_ball (hm : 0 < m) (P : V →L[ℝ] V)
    (hP : GaussianResidualProjection P)
    (hRank : 3*m ≤ 4*Module.finrank ℝ (LinearMap.range P.toLinearMap)) (μ a : V) :
    (stdGaussian V) {z | ∑ i, |(μ+P z) i-a i| ≤ (m:ℝ)/64} ≤
      ENNReal.ofReal (exp (-(m:ℝ)/16)) := by
  classical
  let A := residualProjectionMatrix P
  let k := Module.finrank ℝ (LinearMap.range P.toLinearMap)
  have hk : 0 < k := by change 3*m ≤ 4*k at hRank; omega
  have hkm : k ≤ m := by
    have h := Submodule.finrank_le (LinearMap.range P.toLinearMap)
    simpa [k] using h
  obtain ⟨J,hJ,hD⟩ := exists_large_principal_minor_of_projection_charpoly A hkm
    (residualProjectionMatrix_charpoly P hP)
  let e : Fin k ≃ J := (J.equivFinOfCardEq hJ).symm
  let j : Fin k → Fin m := fun i => (e i).val
  let C := A.submatrix j j
  have hC : ((2:ℝ)^m)⁻¹ ≤ C.det := by
    have he : C=(A.submatrix (Subtype.val : J → Fin m) (Subtype.val : J → Fin m)).submatrix e e := rfl
    rw [he,Matrix.det_submatrix_equiv_self]
    exact hD
  have hC0 : 0 < C.det := (by positivity : 0 < ((2:ℝ)^m)⁻¹).trans_le hC
  have hPos := (residualProjectionMatrix_properties P hP).1
  have hCC := hPos.submatrix j
  let T := fun z : V => (μ-a)+P z
  let R := coordinateRestriction j
  let F := fun z : V => (R (T z)).ofLp
  let S := {y : Fin k → ℝ | ∑ i, |y i| ≤ (m:ℝ)/64}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hF : Measurable F := by unfold F R T; fun_prop
  have hLaw : (stdGaussian V).map F =
      (multivariateGaussian (R (μ-a)) C).map (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) := by
    have hT := residual_gaussian_multivariateGaussian P hP (μ-a)
    have hR := mapped_multivariateGaussian_coordinateRestriction j (μ-a) hPos
    rw [← hR,← hT,Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hDen := gaussian_coordinates_le_volume_inverse_determinant (R (μ-a)) hCC hC0
  rw [← hLaw] at hDen
  have hBase : (2:ℝ)^m=exp ((m:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  have hFac : (sqrt C.det)⁻¹ ≤ exp ((m:ℝ)*log 2/2) := by
    have hX : 0 < exp ((m:ℝ)*log 2/2) := exp_pos _
    apply (inv_le_of_inv_le₀ hX)
    have hSq : (exp ((m:ℝ)*log 2/2))⁻¹ ^ 2 = ((2:ℝ)^m)⁻¹ := by
      rw [hBase,← exp_neg,← exp_nat_mul,← exp_neg]
      congr 1
      ring
    apply (le_sqrt (by positivity) hC0.le).2
    rwa [hSq]
  have hDen' : (stdGaussian V).map F ≤ ENNReal.ofReal (exp ((m:ℝ)*log 2/2)) • volume := by
    apply hDen.trans
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hFac) le_rfl
  have hSmall := l1_dominated_small_ball hk hRank ((stdGaussian V).map F) hDen'
  change ((stdGaussian V).map F) S ≤ _ at hSmall
  rw [Measure.map_apply hF hS] at hSmall
  apply (measure_mono ?_).trans hSmall
  intro z hz
  change (∑ i, |(μ+P z) i-a i|) ≤ (m:ℝ)/64 at hz
  change (∑ i, |F z i|) ≤ (m:ℝ)/64
  have hEq (i : Fin k) : F z i=(μ+P z) (j i)-a (j i) := by
    simp only [F,R,T,coordinateRestriction_apply]
    change μ (j i)-a (j i)+(P z) (j i)=μ (j i)+(P z) (j i)-a (j i)
    ring
  simp only [hEq]
  apply le_trans ?_ hz
  have hInject : Function.Injective j := Subtype.val_injective.comp e.injective
  let u := fun i : Fin m => |(μ+P z) i-a i|
  have hSum : ∑ i : Fin k, u (j i) = ∑ i ∈ Finset.univ.image j, u i := by
    rw [Finset.sum_image (fun i _ j _ h => hInject h)]
  change (∑ i : Fin k, u (j i)) ≤ ∑ i : Fin m, u i
  rw [hSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)

end
end DiffusionLower.Revision20261203
