import SqrtDiffusion.Posterior.GaussianLinearization

/-! # Dimension-free moments of actual Gaussian linear maps -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Continuous Euclidean linear map with exactly the given matrix rows. -/
def gaussianMatrixLinearMap (A : ι → ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := by
  classical
  exact ∑ i, (innerSL ℝ (WithLp.toLp 2 (A i))).smulRight (EuclideanSpace.single i 1)

theorem gaussianMatrixLinearMap_apply (A : ι → ι → ℝ) (g : EuclideanSpace ℝ ι) (i : ι) :
    gaussianMatrixLinearMap A g i = ⟪WithLp.toLp 2 (A i), g⟫ := by
  classical
  simp [gaussianMatrixLinearMap, ContinuousLinearMap.smulRight_apply, Pi.single_apply]

/-- Gaussian L² membership follows from the actual continuous linear map. -/
theorem memLp_two_gaussianMatrixLinearMap (A : ι → ι → ℝ) :
    MemLp (gaussianMatrixLinearMap A) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).continuousLinearMap_comp
    (gaussianMatrixLinearMap A)

/-- Exact Gaussian second moment, with the actual Frobenius square. -/
theorem integral_norm_sq_gaussianMatrixLinearMap (A : ι → ι → ℝ) :
    ∫ g, ‖gaussianMatrixLinearMap A g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = frobeniusSq A := by
  have heq (g : EuclideanSpace ℝ ι) : ‖gaussianMatrixLinearMap A g‖ ^ 2 =
      ∑ i, ⟪WithLp.toLp 2 (A i), g⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [gaussianMatrixLinearMap_apply]
  simp_rw [heq]
  rw [integral_finsetSum]
  · have hint (i : ι) : (∫ g : EuclideanSpace ℝ ι, ⟪WithLp.toLp 2 (A i), g⟫ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι)) = ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [pow_two] using
        integral_inner_mul_inner_stdGaussian (WithLp.toLp 2 (A i)) (WithLp.toLp 2 (A i))
    simp only [hint, EuclideanSpace.real_norm_sq_eq]
    rfl
  · intro i _
    have h : MemLp (fun g : EuclideanSpace ℝ ι => ⟪WithLp.toLp 2 (A i), g⟫) 2
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).const_inner _
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h

/-- Norm exactly controlled by the Gaussian Frobenius second moment. -/
theorem eLpNorm_two_gaussianMatrixLinearMap (A : ι → ι → ℝ) :
    eLpNorm (gaussianMatrixLinearMap A) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (frobeniusSq A)) := by
  have hn : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
  apply eLpNorm_two_le_of_integral_norm_sq_le _ (memLp_two_gaussianMatrixLinearMap A) _ (by positivity)
  rw [Real.sq_sqrt hn, integral_norm_sq_gaussianMatrixLinearMap]

/-- True vector Gaussian Mehler averaging multiplies a linear map by `ρ`. -/
theorem gaussianMehler_gaussianMatrixLinearMap (ρ : ℝ) (A : ι → ι → ℝ) :
    gaussianMehler ρ (gaussianMatrixLinearMap A) = ρ • gaussianMatrixLinearMap A := by
  funext g
  unfold gaussianMehler
  simp only [map_add, map_smul]
  have hi : Integrable (gaussianMatrixLinearMap A) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (memLp_two_gaussianMatrixLinearMap A).integrable (by norm_num)
  have hmean : (∫ g, gaussianMatrixLinearMap A g ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    simpa only [id_eq, integral_id_stdGaussian, map_zero] using
      (gaussianMatrixLinearMap A).integral_comp_comm
        (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι)))
  rw [integral_add (f := fun _ => ρ • gaussianMatrixLinearMap A g)
    (g := fun h => Real.sqrt (1 - ρ ^ 2) • gaussianMatrixLinearMap A h)
    (integrable_const _) (hi.smul (Real.sqrt (1 - ρ ^ 2)))]
  simp_rw [integral_smul]
  rw [hmean]
  simp

/-- At every admissible real exponent, an actual Gaussian linear map has a
moment bound independent of its ambient dimension. -/
theorem gaussianMatrixLinearMap_hypercontractive (ρ p : ℝ) (hp : 2 ≤ p)
    (hρpos : 0 < ρ) (hρ : ρ ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1) (A : ι → ι → ℝ) :
    MemLp (gaussianMatrixLinearMap A) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianMatrixLinearMap A) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (ρ⁻¹ * Real.sqrt (frobeniusSq A)) := by
  have hc := gaussianMehler_hypercontractive ρ p hp (by rwa [abs_of_pos hρpos]) hρp
    (memLp_two_gaussianMatrixLinearMap A)
  rw [gaussianMehler_gaussianMatrixLinearMap] at hc
  have heq : ρ⁻¹ • (ρ • (gaussianMatrixLinearMap A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) =
      (gaussianMatrixLinearMap A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hρpos), one_smul]
  have hm := hc.1.const_smul ρ⁻¹
  rw [heq] at hm
  refine ⟨hm, ?_⟩
  have hn : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
  calc
    _ = eLpNorm (ρ⁻¹ • (ρ • (gaussianMatrixLinearMap A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)))
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by rw [heq]
    _ = ENNReal.ofReal ρ⁻¹ * eLpNorm (ρ • (gaussianMatrixLinearMap A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
      rw [eLpNorm_const_smul]
      congr 1
      exact Real.enorm_eq_ofReal (inv_nonneg.mpr hρpos.le)
    _ ≤ ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal (Real.sqrt (frobeniusSq A)) := by
      gcongr
      exact hc.2.trans (eLpNorm_two_gaussianMatrixLinearMap A)
    _ = _ := by rw [ENNReal.ofReal_mul (inv_nonneg.mpr hρpos.le)]

/-- Dimension-free Gaussian matrix moments with the explicit constant one
and the optimal hypercontractive factor `sqrt(p-1)`. -/
theorem gaussianMatrixLinearMap_memLp_bound (p : ℝ) (hp : 2 ≤ p) (A : ι → ι → ℝ) :
    MemLp (gaussianMatrixLinearMap A) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianMatrixLinearMap A) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.sqrt (p - 1) * Real.sqrt (frobeniusSq A)) := by
  let ρ := 1 / Real.sqrt (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hspos : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.mpr hp1
  have hs : 1 ≤ Real.sqrt (p - 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ p - 1 by linarith)
  have hρpos : 0 < ρ := one_div_pos.mpr hspos
  have hρ : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_iff₀ hspos]; linarith
  have hρp : (p - 1) * ρ ^ 2 ≤ 1 := by
    have heq : (p - 1) * ρ ^ 2 = 1 := by
      dsimp [ρ]
      rw [div_pow, Real.sq_sqrt hp1.le]
      field_simp
    exact heq.le
  have h := gaussianMatrixLinearMap_hypercontractive ρ p hp hρpos hρ hρp A
  simpa only [ρ, one_div, inv_inv] using h

end SqrtDiffusion.Posterior
