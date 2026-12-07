import SqrtDiffusion.Simulation.PhysicalTimeReference
import SqrtDiffusion.Oracle.AffineGaussianDensity
import SqrtDiffusion.Posterior.GaussianProjectionMoments
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Physical-time reference density and starting-point derivative

Exact density for the existing physical-time Gaussian reference law. The frozen
source is `top_down_proof.tex`, SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`eq:bounded-gaussian-reference` and the Gaussian logarithmic derivative preceding
`eq:gaussian-reference-gradient` (lines 2634 and 2670–2672).

Positive-gap density formulas require eta > 0, alpha >= 0, s < t. The zero-gap
law is the existing `referenceLaw_self`, a Dirac measure. No target diffusion
law or estimator-accuracy assertion is assumed or concluded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The exact Lebesgue density of the positive-gap reference transition. -/
def referenceDensity (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (s t : ℝ) (z y : E d) : ℝ :=
  Oracle.affineGaussianDensity (Real.sqrt (variance eta alpha (t-s)))
    (referenceMean d alpha gamma s t z) y

/-- Directional starting-point derivative of the reference density. -/
def referenceForwardFactor (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (s t : ℝ) (v z y : E d) : ℝ :=
  damping alpha (t-s) * ⟪v,y-referenceMean d alpha gamma s t z⟫ /
    variance eta alpha (t-s) * referenceDensity d eta alpha gamma s t z y

lemma referenceDensity_pos (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z y : E d) :
    0 < referenceDensity d eta alpha gamma s t z y :=
  Oracle.affineGaussianDensity_pos _
    (Real.sqrt_pos.mpr (variance_pos heta halpha (sub_pos.mpr hst))) _ _

/-- Fixed-time Gaussian density needs only values of gamma, not regularity. -/
theorem referenceLaw_eq_withDensity (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z : E d) :
    referenceLaw d eta alpha gamma s t z = (volume : Measure (E d)).withDensity
      (fun y => ENNReal.ofReal (referenceDensity d eta alpha gamma s t z y)) :=
  Oracle.gaussian_affine_eq_withDensity _
    (Real.sqrt_pos.mpr (variance_pos heta halpha (sub_pos.mpr hst))) _

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_referenceDensity (d : ℕ) (eta alpha : ℝ)
    {gamma : ℝ → E d} (hgamma : Measurable gamma)
    {s t : Ω → ℝ} {z y : Ω → E d}
    (hs : Measurable s) (ht : Measurable t) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun w => referenceDensity d eta alpha gamma (s w) (t w) (z w) (y w)) := by
  have hm := measurable_referenceMean d alpha hgamma hs ht hz
  have hv := (measurable_variance eta alpha).comp (ht.sub hs)
  unfold referenceDensity Oracle.affineGaussianDensity
  fun_prop

lemma measurable_referenceForwardFactor (d : ℕ) (eta alpha : ℝ)
    {gamma : ℝ → E d} (hgamma : Measurable gamma)
    {s t : Ω → ℝ} {v z y : Ω → E d}
    (hs : Measurable s) (ht : Measurable t)
    (hv : Measurable v) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun w => referenceForwardFactor d eta alpha gamma
      (s w) (t w) (v w) (z w) (y w)) := by
  exact ((((measurable_damping alpha).comp (ht.sub hs)).mul
    (hv.inner (hy.sub (measurable_referenceMean d alpha hgamma hs ht hz)))).div
    ((measurable_variance eta alpha).comp (ht.sub hs))).mul
    (measurable_referenceDensity d eta alpha hgamma hs ht hz hy)

end Measurability

lemma continuous_referenceDensity_terminal (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (s t : ℝ) (z : E d) :
    Continuous (referenceDensity d eta alpha gamma s t z) := by
  unfold referenceDensity Oracle.affineGaussianDensity
  fun_prop

lemma continuous_referenceForwardFactor_terminal (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (s t : ℝ) (v z : E d) :
    Continuous (referenceForwardFactor d eta alpha gamma s t v z) := by
  unfold referenceForwardFactor
  exact ((continuous_const.mul (continuous_const.inner
    (continuous_id.sub continuous_const))).div_const _).mul
    (continuous_referenceDensity_terminal d eta alpha gamma s t z)

/-- Density written with the original variance, without a normalized drift. -/
lemma referenceDensity_eq (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z y : E d) :
    referenceDensity d eta alpha gamma s t z y =
      (Real.sqrt (variance eta alpha (t-s)))⁻¹ ^ d * Channel.gaussianConstant (Fin d) *
      Real.exp (-‖y-referenceMean d alpha gamma s t z‖ ^ 2 /
        (2 * variance eta alpha (t-s))) := by
  unfold referenceDensity Oracle.affineGaussianDensity
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (variance_pos heta halpha (sub_pos.mpr hst)).le, Fintype.card_fin]
  congr 2
  ring

/-- Frechet derivative in the starting point, with the physical damping and variance. -/
theorem hasFDerivAt_referenceDensity_start (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z y : E d) :
    HasFDerivAt (fun x => referenceDensity d eta alpha gamma s t x y)
      ((referenceDensity d eta alpha gamma s t z y * damping alpha (t-s) /
        variance eta alpha (t-s)) • (innerSL ℝ (y-referenceMean d alpha gamma s t z))) z := by
  let V := variance eta alpha (t-s)
  let D := damping alpha (t-s)
  let C := (Real.sqrt V)⁻¹ ^ d * Channel.gaussianConstant (Fin d)
  have hm : HasFDerivAt (referenceMean d alpha gamma s t)
      (D • ContinuousLinearMap.id ℝ (E d)) z := by
    unfold referenceMean
    exact
      (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (gamma s)).const_smul (damping alpha (t-s))).const_add
        (gamma t)
  have hn := ((hm.const_sub y).norm_sq.neg.mul_const ((2*V)⁻¹)).exp.const_mul C
  have he : (fun x => C * Real.exp (-‖y-referenceMean d alpha gamma s t x‖^2/(2*V))) =
      (fun x => referenceDensity d eta alpha gamma s t x y) := by
    funext x
    exact (referenceDensity_eq d heta halpha hst gamma x y).symm
  simp only [Pi.neg_apply, ← div_eq_mul_inv] at hn
  rw [he] at hn
  convert hn using 1
  ext v
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_right, inner_neg_right]
  rw [referenceDensity_eq d heta halpha hst gamma z y]
  dsimp [C, D, V]
  ring

/-- The displayed scalar forward factor really is the starting-point derivative. -/
theorem fderiv_referenceDensity_start_apply (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z y : E d) :
    fderiv ℝ (fun x => referenceDensity d eta alpha gamma s t x y) z v =
      referenceForwardFactor d eta alpha gamma s t v z y := by
  rw [(hasFDerivAt_referenceDensity_start d heta halpha hst gamma z y).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    referenceForwardFactor, real_inner_comm (y-referenceMean d alpha gamma s t z) v]
  ring

/-- Actual derivative of the logarithmic density in the starting point. -/
theorem hasFDerivAt_log_referenceDensity_start (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z y : E d) :
    HasFDerivAt (fun x => Real.log (referenceDensity d eta alpha gamma s t x y))
      ((damping alpha (t-s) / variance eta alpha (t-s)) •
        (innerSL ℝ (y-referenceMean d alpha gamma s t z))) z := by
  have hp := (referenceDensity_pos d heta halpha hst gamma z y).ne'
  convert (hasFDerivAt_referenceDensity_start d heta halpha hst gamma z y).log hp using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp

/-- The physical score multiplier at an actual standard-normal draw. -/
lemma referenceScore_at_draw (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z g : E d) :
    damping alpha (t-s) *
        ⟪v,referenceDraw d eta alpha gamma s t z g-referenceMean d alpha gamma s t z⟫ /
        variance eta alpha (t-s) =
      damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s)) * ⟪v,g⟫ := by
  have hV := variance_pos heta halpha (sub_pos.mpr hst)
  have hs := Real.sq_sqrt hV.le
  have hσ := (Real.sqrt_pos.mpr hV).ne'
  simp only [referenceDraw, add_sub_cancel_left, inner_smul_right]
  field_simp
  rw [hs]
  ring

/-- The source's log-derivative at a realized reference transition. -/
theorem fderiv_log_referenceDensity_at_draw (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z g : E d) :
    fderiv ℝ (fun x => Real.log (referenceDensity d eta alpha gamma s t x
      (referenceDraw d eta alpha gamma s t z g))) z v =
      damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s)) * ⟪v,g⟫ := by
  rw [(hasFDerivAt_log_referenceDensity_start d heta halpha hst gamma z _).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [real_inner_comm]
  convert referenceScore_at_draw d heta halpha hst gamma v z g using 1
  ring

lemma referenceForwardFactor_at_draw (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z g : E d) :
    referenceForwardFactor d eta alpha gamma s t v z (referenceDraw d eta alpha gamma s t z g) =
      (damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s)) * ⟪v,g⟫) *
        referenceDensity d eta alpha gamma s t z (referenceDraw d eta alpha gamma s t z g) := by
  unfold referenceForwardFactor
  rw [referenceScore_at_draw d heta halpha hst gamma v z g]

/-- Bounded measurable tests times the genuine Gaussian scalar projection are integrable. -/
lemma integrable_referenceDraw_tested_projection (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (s t : ℝ) (v z : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hb : ∀ y, |φ y| ≤ L) :
    Integrable (fun g => ⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g))
      (stdGaussian (E d)) := by
  have hi := (Posterior.memLp_two_gaussianProjection v).integrable (by norm_num)
  apply (hi.norm.const_mul L).mono'
    ((measurable_const.inner measurable_id).mul
      (hφ.comp (continuous_referenceDraw_noise d eta alpha gamma s t z).measurable)).aestronglyMeasurable
  exact Eventually.of_forall fun g => by
    change ‖⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g)‖ ≤ L * ‖⟪v,g⟫‖
    rw [norm_mul, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- Physical weighted Gaussian change of variables, with both integrability claims.
The proof uses the existing reference law, its actual affine draw, and its density. -/
theorem referenceForwardFactor_integral (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hb : ∀ y, |φ y| ≤ L) :
    Integrable (fun y => φ y * referenceForwardFactor d eta alpha gamma s t v z y) volume ∧
    Integrable (fun g => ⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g))
      (stdGaussian (E d)) ∧
    (∫ y, φ y * referenceForwardFactor d eta alpha gamma s t v z y) =
      damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s)) *
        ∫ g, ⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g) ∂stdGaussian (E d) := by
  let A := referenceDraw d eta alpha gamma s t z
  let ρ : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (referenceDensity d eta alpha gamma s t z y)
  let F : E d → ℝ := fun y => φ y *
    (damping alpha (t-s) * ⟪v,y-referenceMean d alpha gamma s t z⟫ / variance eta alpha (t-s))
  have hA : Measurable A := (continuous_referenceDraw_noise d eta alpha gamma s t z).measurable
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hρ : Measurable ρ :=
    (continuous_referenceDensity_terminal d eta alpha gamma s t z).measurable.ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure (E d)), ρ y < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρreal (y) : (ρ y).toReal = referenceDensity d eta alpha gamma s t z y :=
    ENNReal.toReal_ofReal (referenceDensity_pos d heta halpha hst gamma z y).le
  have hmap : (stdGaussian (E d)).map A = (volume : Measure (E d)).withDensity ρ :=
    referenceLaw_eq_withDensity d heta halpha hst gamma z
  have heq (g) : F (A g) = (damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s))) *
      (⟪v,g⟫ * φ (A g)) := by
    dsimp only [F, A]
    rw [referenceScore_at_draw d heta halpha hst gamma v z g]
    ring
  have hi := integrable_referenceDraw_tested_projection d eta alpha gamma s t v z φ hφ L hb
  have hiFA : Integrable (F ∘ A) (stdGaussian (E d)) := by
    change Integrable (fun g => F (A g)) _
    simp_rw [heq]
    exact hi.const_mul _
  have hiF : Integrable F ((volume : Measure (E d)).withDensity ρ) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable hA.aemeasurable).2 hiFA
  have he (y) : (ρ y).toReal • F y = φ y * referenceForwardFactor d eta alpha gamma s t v z y := by
    rw [hρreal]
    dsimp only [F, referenceForwardFactor, smul_eq_mul]
    ring
  have hiy := (integrable_withDensity_iff_integrable_smul' hρ hfin).1 hiF
  simp_rw [he] at hiy
  refine ⟨hiy, hi, ?_⟩
  calc
    _ = ∫ y, (ρ y).toReal • F y := by simp_rw [he]
    _ = ∫ y, F y ∂(volume : Measure (E d)).withDensity ρ :=
      (integral_withDensity_eq_integral_toReal_smul hρ hfin F).symm
    _ = ∫ g, F (A g) ∂stdGaussian (E d) := by
      rw [← hmap]
      exact integral_map hA.aemeasurable hF.aestronglyMeasurable
    _ = _ := by simp_rw [heq]; exact integral_const_mul _ _

/-- The Gaussian projection expectation equals the tested starting-point derivative
with the exact physical standard-deviation/damping factor. -/
theorem gaussian_factor_integral (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hb : ∀ y, |φ y| ≤ L) :
    (∫ g, ⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g) ∂stdGaussian (E d)) =
      Real.sqrt (variance eta alpha (t-s)) / damping alpha (t-s) *
        ∫ y, φ y * referenceForwardFactor d eta alpha gamma s t v z y := by
  rw [(referenceForwardFactor_integral d heta halpha hst gamma v z φ hφ L hb).2.2]
  have hσ := (Real.sqrt_pos.mpr (variance_pos heta halpha (sub_pos.mpr hst))).ne'
  have hD := (damping_pos alpha (t-s)).ne'
  field_simp

/-- Integrating the existing reference law is exactly integration against its density. -/
theorem referenceLaw_integral (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z : E d) (φ : E d → ℝ) :
    (∫ y, φ y ∂referenceLaw d eta alpha gamma s t z) =
      ∫ y, φ y * referenceDensity d eta alpha gamma s t z y := by
  rw [referenceLaw_eq_withDensity d heta halpha hst gamma z,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_referenceDensity_terminal d eta alpha gamma s t z).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (referenceDensity_pos d heta halpha hst gamma z y).le]
    exact mul_comm _ _

/-- Transfer of genuine integrability in either direction for the positive-gap law. -/
theorem referenceLaw_integrable_iff (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z : E d) (φ : E d → ℝ) :
    Integrable φ (referenceLaw d eta alpha gamma s t z) ↔
      Integrable (fun y => φ y * referenceDensity d eta alpha gamma s t z y) volume := by
  rw [referenceLaw_eq_withDensity d heta halpha hst gamma z,
    integrable_withDensity_iff_integrable_smul'
      (continuous_referenceDensity_terminal d eta alpha gamma s t z).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun y => (ENNReal.ofReal (referenceDensity d eta alpha gamma s t z y)).toReal • φ y) =
      (fun y => φ y * referenceDensity d eta alpha gamma s t z y) := by
    funext y
    rw [ENNReal.toReal_ofReal (referenceDensity_pos d heta halpha hst gamma z y).le]
    exact mul_comm _ _
  rw [he]

/-- The positive reference density has total mass one and is integrable. -/
theorem referenceDensity_integrable_mass_one (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z : E d) :
    Integrable (referenceDensity d eta alpha gamma s t z) volume ∧
      (∫ y, referenceDensity d eta alpha gamma s t z y) = 1 := by
  constructor
  · simpa only [one_mul] using
      (referenceLaw_integrable_iff d heta halpha hst gamma z (fun _ => 1)).1 (integrable_const 1)
  · simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul] using
      (referenceLaw_integral d heta halpha hst gamma z (fun _ => 1)).symm

/-- Dimension-free L1 bound of the actual Gaussian projection. The proof is the
scalar L2-to-L1 argument also used by `integral_abs_stdGaussian_inner_le`. -/
lemma integral_abs_referenceProjection_le (d : ℕ) (v : E d) :
    (∫ g, |⟪v,g⟫| ∂stdGaussian (E d)) ≤ ‖v‖ := by
  have hi := (Posterior.memLp_two_gaussianProjection v).integrable (by norm_num)
  have hb : ENNReal.ofReal (∫ g, |⟪v,g⟫| ∂stdGaussian (E d)) ≤ ENNReal.ofReal ‖v‖ := by
    calc
      _ = eLpNorm (fun g => ⟪v,g⟫) 1 (stdGaussian (E d)) := by
        rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hi]
        simp only [Real.norm_eq_abs]
      _ ≤ eLpNorm (fun g => ⟪v,g⟫) 2 (stdGaussian (E d)) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ _ := Posterior.eLpNorm_two_gaussianProjection v
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hb

/-- Uniform bound for the Gaussian expectation entering the physical time Jacobian. -/
theorem abs_integral_referenceDraw_tested_projection_le (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (s t : ℝ) (v z : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y, |φ y| ≤ L) :
    |∫ g, ⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g) ∂stdGaussian (E d)| ≤ L * ‖v‖ := by
  have hi := integrable_referenceDraw_tested_projection d eta alpha gamma s t v z φ hφ L hb
  have hip := (Posterior.memLp_two_gaussianProjection v).integrable (by norm_num)
  calc
    _ ≤ ∫ g, ‖⟪v,g⟫ * φ (referenceDraw d eta alpha gamma s t z g)‖ ∂stdGaussian (E d) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ g, L * ‖⟪v,g⟫‖ ∂stdGaussian (E d) := by
      apply integral_mono_ae hi.norm (hip.norm.const_mul L)
      exact Eventually.of_forall fun g => by
        dsimp only
        rw [norm_mul, mul_comm L]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    _ = L * ∫ g, |⟪v,g⟫| ∂stdGaussian (E d) := by
      simp only [Real.norm_eq_abs, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_referenceProjection_le d v) hL

end SqrtDiffusion.Simulation.PhysicalTime
