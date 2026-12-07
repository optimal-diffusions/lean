import SqrtDiffusion.Channel.GaussianCoordinateIntegrationByParts
import SqrtDiffusion.Channel.TimeContinuity

/-! Vector Gaussian integration by parts with explicit integrability hypotheses.
The scalar coordinate theorem applies to the actual Mathlib standard Gaussian.
This module proves divergence duality, not its quadratic isometry or a Sobolev
closure theorem. All derivability and product-integrability obligations remain
visible in the statements. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
omit [DecidableEq ι] in
lemma operatorTrace_eq_sum_coordinate (T : E →L[ℝ] E) :
    operatorTrace T = ∑ i, T (EuclideanSpace.basisFun ι ℝ i) i := by
  change LinearMap.trace ℝ E T.toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_inner]

lemma stdGaussian_integral_inner_eq_trace {U : E → E} {DU : E → E →L[ℝ] E}
    (hU : ∀ z, HasFDerivAt U (DU z) z)
    (hUi : ∀ i, Integrable (fun z => U z i) (stdGaussian E))
    (hDUi : ∀ i, Integrable (fun z => DU z (EuclideanSpace.basisFun ι ℝ i) i) (stdGaussian E))
    (hprod : ∀ i, Integrable (fun z => z i * U z i) (stdGaussian E)) :
    (∫ z, inner ℝ z (U z) ∂stdGaussian E) = ∫ z, operatorTrace (DU z) ∂stdGaussian E := by
  have hi (i : ι) : (∫ z, z i * U z i ∂stdGaussian E) =
      ∫ z, DU z (EuclideanSpace.basisFun ι ℝ i) i ∂stdGaussian E := by
    apply stdGaussian_integral_coordinate_mul_of_hasFDerivAt i
      (f' := fun z => (EuclideanSpace.proj i).comp (DU z)) _ (hUi i) (hDUi i) (hprod i)
    intro z
    exact (EuclideanSpace.proj i).hasFDerivAt.comp z (hU z)
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, operatorTrace_eq_sum_coordinate]
  simp_rw [mul_comm]
  rw [integral_finsetSum _ (fun i _ => hprod i), integral_finsetSum _ (fun i _ => hDUi i)]
  exact Finset.sum_congr rfl (fun i _ => hi i)

lemma stdGaussian_integral_inner_eq_trace_of_memLp {U : E → E} {DU : E → E →L[ℝ] E}
    (hU : ∀ z, HasFDerivAt U (DU z) z)
    (hU2 : MemLp U 2 (stdGaussian E)) (hDU1 : Integrable DU (stdGaussian E)) :
    (∫ z, inner ℝ z (U z) ∂stdGaussian E) = ∫ z, operatorTrace (DU z) ∂stdGaussian E := by
  apply stdGaussian_integral_inner_eq_trace hU
  · intro i
    exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).integrable_comp (hU2.integrable (by norm_num))
  · intro i
    exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).integrable_comp (hDU1.apply_continuousLinearMap _)
  · intro i
    have hx : MemLp (fun z : E => z i) 2 (stdGaussian E) := by
      simpa only [EuclideanSpace.basisFun_inner, id_eq] using
        (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
    have hu : MemLp (fun z : E => U z i) 2 (stdGaussian E) := by
      simpa only [EuclideanSpace.basisFun_inner, id_eq] using
        hU2.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
    exact hx.integrable_mul hu

lemma stdGaussian_divergence_duality {U : E → E} {DU : E → E →L[ℝ] E}
    {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (hU : ∀ z, HasFDerivAt U (DU z) z) (hf : ∀ z, HasFDerivAt f (Df z) z)
    (hprod : MemLp (fun z => f z • U z) 2 (stdGaussian E))
    (hDprod : Integrable (fun z => f z • DU z + (Df z).smulRight (U z)) (stdGaussian E))
    (htrace : Integrable (fun z => f z * operatorTrace (DU z)) (stdGaussian E))
    (hpair : Integrable (fun z => Df z (U z)) (stdGaussian E)) :
    (∫ z, f z * (inner ℝ z (U z) - operatorTrace (DU z)) ∂stdGaussian E) =
      ∫ z, Df z (U z) ∂stdGaussian E := by
  have h := stdGaussian_integral_inner_eq_trace_of_memLp
    (fun z => (hf z).smul (hU z)) hprod hDprod
  change (∫ z, inner ℝ z (f z • U z) ∂stdGaussian E) =
    ∫ z, operatorTrace (f z • DU z + (Df z).smulRight (U z)) ∂stdGaussian E at h
  simp only [inner_smul_right, map_add, map_smul, operatorTrace_smulRight, smul_eq_mul] at h
  rw [integral_add htrace hpair] at h
  have hi : Integrable (fun z => f z * inner ℝ z (U z)) (stdGaussian E) := by
    have hG : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
    have hn := hG.norm.integrable_mul hprod.norm
    have hi : Integrable (fun z => inner ℝ z (f z • U z)) (stdGaussian E) := by
      apply hn.mono' (hG.aestronglyMeasurable.inner (𝕜 := ℝ) hprod.aestronglyMeasurable)
      exact Filter.Eventually.of_forall (fun z => norm_inner_le_norm (𝕜 := ℝ) z (f z • U z))
    simpa only [inner_smul_right] using hi
  simp_rw [mul_sub]
  rw [integral_sub hi htrace]
  linarith

end SqrtDiffusion.Channel
