import SqrtDiffusion.Simulation.GaussianBridgeGeometry
import SqrtDiffusion.Oracle.AffineGaussianDensity

/-!
# Heat densities and the one-step Gaussian bridge quotient

The heat density is the actual density of a standard Gaussian scaled by
`sqrt (2 * r)`. All statements include the zero-dimensional Euclidean space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Simulation

/-- The heat kernel for the diffusion with covariance `2 * r` times identity. -/
def heatDensity (d : ℕ) (r : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Oracle.affineGaussianDensity (Real.sqrt (2 * r)) 0 z

lemma heatDensity_pos (d : ℕ) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin d)) : 0 < heatDensity d r z :=
  Oracle.affineGaussianDensity_pos _ (Real.sqrt_pos.mpr (by positivity)) _ _

lemma measurable_heatDensity (d : ℕ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => heatDensity d p.1 p.2) := by
  unfold heatDensity Oracle.affineGaussianDensity
  fun_prop

lemma heatGaussian_eq_withDensity (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => Real.sqrt (2 * r) • g) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun z => ENNReal.ofReal (heatDensity d r z)) := by
  simpa only [zero_add, heatDensity] using
    Oracle.gaussian_affine_eq_withDensity (ι := Fin d) (Real.sqrt (2 * r))
      (Real.sqrt_pos.mpr (by positivity)) 0

lemma affineGaussianDensity_sqrt_eq (d : ℕ) {v : ℝ} (hv : 0 ≤ v)
    (m z : EuclideanSpace ℝ (Fin d)) :
    Oracle.affineGaussianDensity (Real.sqrt v) m z =
      (Real.sqrt v)⁻¹ ^ d * Channel.gaussianConstant (Fin d) *
        Real.exp (-‖z - m‖ ^ 2 / (2 * v)) := by
  unfold Oracle.affineGaussianDensity
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hv,
    Fintype.card_fin]
  congr 2
  ring

lemma heatDensity_eq (d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (z : EuclideanSpace ℝ (Fin d)) :
    heatDensity d r z =
      (Real.sqrt (2 * r))⁻¹ ^ d * Channel.gaussianConstant (Fin d) *
        Real.exp (-‖z‖ ^ 2 / (4 * r)) := by
  rw [heatDensity, affineGaussianDensity_sqrt_eq d (by positivity), sub_zero]
  congr 2
  ring

lemma bridgeHeat_quadratic_identity {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h u : ℝ} (hu : 0 < u) (huh : u < h) (p q : E) :
    -‖p‖ ^ 2 / (4 * u) - ‖q - p‖ ^ 2 / (4 * (h - u)) + ‖q‖ ^ 2 / (4 * h) =
      -‖p - (u / h) • q‖ ^ 2 / (2 * (2 * u * (h - u) / h)) := by
  have hh : h ≠ 0 := (lt_trans hu huh).ne'
  have hu' : u ≠ 0 := hu.ne'
  have hhu : h - u ≠ 0 := (sub_pos.mpr huh).ne'
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm q p]
  field_simp
  ring

lemma bridgeHeat_scale_identity {h u : ℝ} (hu : 0 < u) (huh : u < h) :
    Real.sqrt (2 * u * (h - u) / h) =
      Real.sqrt (2 * u) * Real.sqrt (2 * (h - u)) / Real.sqrt (2 * h) := by
  have hh : 0 < h := lt_trans hu huh
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * u),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * (h-u)),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * h),
    Real.sq_sqrt (bridgeStep_variance_pos hu huh).le]
  ring

/-- The heat-kernel quotient is exactly the conditional-normal density. -/
lemma heatDensity_one_step (d : ℕ) {h u : ℝ} (hu : 0 < u) (huh : u < h)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    heatDensity d u (z - x) * heatDensity d (h - u) (y - z) /
        heatDensity d h (y - x) =
      Oracle.affineGaussianDensity (Real.sqrt (2 * u * (h - u) / h))
        (bridgeMean h x y u) z := by
  have hh : 0 < h := lt_trans hu huh
  have hhu : 0 < h - u := sub_pos.mpr huh
  have ha : Real.sqrt (2 * u) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb : Real.sqrt (2 * (h-u)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : Real.sqrt (2 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hC : Channel.gaussianConstant (Fin d) ≠ 0 := Channel.gaussianConstant_pos.ne'
  have hcoef :
      ((Real.sqrt (2 * u))⁻¹ ^ d * Channel.gaussianConstant (Fin d)) *
          ((Real.sqrt (2 * (h-u)))⁻¹ ^ d * Channel.gaussianConstant (Fin d)) /
          ((Real.sqrt (2 * h))⁻¹ ^ d * Channel.gaussianConstant (Fin d)) =
        (Real.sqrt (2 * u * (h-u) / h))⁻¹ ^ d * Channel.gaussianConstant (Fin d) := by
    rw [bridgeHeat_scale_identity hu huh]
    simp only [inv_pow, div_pow, mul_pow]
    field_simp
  have hzm : z - bridgeMean h x y u = (z-x) - (u/h) • (y-x) := by
    unfold bridgeMean
    abel
  have hyz : y-z = (y-x) - (z-x) := by abel
  have hexp : -‖z-x‖ ^ 2 / (4 * u) + -‖y-z‖ ^ 2 / (4 * (h-u)) -
        -‖y-x‖ ^ 2 / (4*h) =
      -‖z - bridgeMean h x y u‖ ^ 2 / (2 * (2*u*(h-u)/h)) := by
    rw [hzm, hyz]
    convert bridgeHeat_quadratic_identity hu huh (z-x) (y-x) using 1
    ring
  rw [heatDensity_eq d hu.le, heatDensity_eq d hhu.le, heatDensity_eq d hh.le,
    affineGaussianDensity_sqrt_eq d (bridgeStep_variance_pos hu huh).le]
  rw [mul_mul_mul_comm, mul_div_mul_comm, ← Real.exp_add, ← Real.exp_sub, hcoef, hexp]

/-- The actual conditional-normal step has the heat quotient as its density. -/
lemma bridgeStep_eq_withDensity_heat (d : ℕ) {h u : ℝ}
    (hu : 0 < u) (huh : u < h) (x y : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (bridgeStep h u x y) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun z => ENNReal.ofReal
          (heatDensity d u (z - x) * heatDensity d (h-u) (y-z) /
            heatDensity d h (y-x))) := by
  simp only [heatDensity_one_step d hu huh]
  exact Oracle.gaussian_affine_eq_withDensity _
    (Real.sqrt_pos.mpr (bridgeStep_variance_pos hu huh)) (bridgeMean h x y u)

end SqrtDiffusion.Simulation
