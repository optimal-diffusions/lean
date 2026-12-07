import SqrtDiffusion.Posterior.GaussianLinearMoments

/-! # Actual scalar Gaussian projection moments -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- True square integrability of an actual standard Gaussian projection. -/
theorem memLp_two_gaussianProjection (u : EuclideanSpace ℝ ι) :
    MemLp (fun g => ⟪u, g⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).const_inner u

/-- Exact L² scale for the scalar Gaussian projection. -/
theorem eLpNorm_two_gaussianProjection (u : EuclideanSpace ℝ ι) :
    eLpNorm (fun g => ⟪u, g⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal ‖u‖ := by
  apply eLpNorm_two_le_of_integral_sq_le_real _ (memLp_two_gaussianProjection u) _ (norm_nonneg _)
  simpa only [pow_two, real_inner_self_eq_norm_sq] using
    (integral_inner_mul_inner_stdGaussian u u).le

/-- Scalar Mehler averaging multiplies the actual projection by `ρ`. -/
theorem gaussianMehler_gaussianProjection (ρ : ℝ) (u : EuclideanSpace ℝ ι) :
    gaussianMehler ρ (fun g => ⟪u, g⟫) = fun g => ρ * ⟪u, g⟫ := by
  funext g
  unfold gaussianMehler
  simp only [inner_add_right, inner_smul_right]
  rw [integral_add (f := fun _ => ρ * ⟪u, g⟫)
    (g := fun h => Real.sqrt (1 - ρ ^ 2) * ⟪u, h⟫) (integrable_const _)
      ((memLp_two_gaussianProjection u).integrable (by norm_num) |>.const_mul _)]
  simp_rw [integral_const_mul]
  rw [show (∫ g, ⟪u, g⟫ ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 from
    integral_strongDual_stdGaussian (innerSL ℝ u)]
  simp

/-- Real Gaussian projection moments from proved scalar hypercontractivity,
with dimension-free constant one and factor `sqrt(p-1)`. -/
theorem gaussianProjection_memLp_bound (p : ℝ) (hp : 2 ≤ p) (u : EuclideanSpace ℝ ι) :
    MemLp (fun g => ⟪u, g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪u, g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.sqrt (p - 1) * ‖u‖) := by
  let ρ := 1 / Real.sqrt (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hspos : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.mpr hp1
  have hs : 1 ≤ Real.sqrt (p - 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ p - 1 by linarith)
  have hρpos : 0 < ρ := one_div_pos.mpr hspos
  have hρ : |ρ| ≤ 1 := by rw [abs_of_pos hρpos]; dsimp [ρ]; rw [div_le_iff₀ hspos]; linarith
  have hρp : (p - 1) * ρ ^ 2 ≤ 1 := by
    have heq : (p - 1) * ρ ^ 2 = 1 := by
      dsimp [ρ]
      rw [div_pow, Real.sq_sqrt hp1.le]
      field_simp
    exact heq.le
  have hc := gaussianMehler_hypercontractive_scalar ρ p hp hρ hρp (memLp_two_gaussianProjection u)
  rw [gaussianMehler_gaussianProjection] at hc
  have heq : (fun g : EuclideanSpace ℝ ι => ρ⁻¹ * (ρ * ⟪u, g⟫)) = fun g => ⟪u, g⟫ := by
    funext g
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hρpos), one_mul]
  have hm := hc.1.const_mul ρ⁻¹
  rw [heq] at hm
  refine ⟨hm, ?_⟩
  calc
    _ = eLpNorm (fun g => ρ⁻¹ * (ρ * ⟪u, g⟫)) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) := by rw [heq]
    _ = ENNReal.ofReal ρ⁻¹ * eLpNorm (fun g => ρ * ⟪u, g⟫) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) := by
      change eLpNorm (ρ⁻¹ • (fun g : EuclideanSpace ℝ ι => ρ * ⟪u, g⟫)) _ _ = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hρpos.le)]
    _ ≤ ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal ‖u‖ := by
      gcongr
      exact hc.2.trans (eLpNorm_two_gaussianProjection u)
    _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρpos.le)]; simp [ρ]

end SqrtDiffusion.Posterior
