import SqrtDiffusion.External.MarkovSemigroups.Instances.WorkInProgress.EuclideanHypercontractive
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import SqrtDiffusion.Posterior.GaussianParity

/-! # Hypercontractivity of actual Gaussian averaging

The finite-product carrier proof is attributed in `External/MarkovSemigroups`.
This module connects it to raw functions, proving the needed integrability
of Gaussian sections independently of equalities of totalized integrals.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SqrtDiffusion.Posterior

noncomputable section

section FiniteProduct

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

/-- Raw finite-product Mehler averaging at correlation `ρ`. -/
def gaussianProductMehler {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ℝ) (f : (Fin n → ℝ) → F) (x : Fin n → ℝ) : F :=
  ∫ y, f (ρ • x + Real.sqrt (1 - ρ ^ 2) • y) ∂GaussianFin.γFin n

/-- A Gaussian orthogonal scalar mix preserves the actual finite product law. -/
theorem measurePreserving_gaussianProductMix (ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (GaussianFin.mixCLM (n := n) ρ σ)
      ((GaussianFin.γFin n).prod (GaussianFin.γFin n)) (GaussianFin.γFin n) :=
  ⟨(GaussianFin.mixCLM (n := n) ρ σ).continuous.measurable,
    GaussianFin.ou_kernel_map_coeff ρ σ hrotation⟩

/-- The joint Gaussian mixing integrand is genuinely integrable for an L² input. -/
theorem integrable_gaussianProductMix (ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (hf : MemLp f 2 (GaussianFin.γFin n)) :
    Integrable (fun z => f (GaussianFin.mixCLM (n := n) ρ σ z))
      ((GaussianFin.γFin n).prod (GaussianFin.γFin n)) := by
  have hmem := hf.comp_measurePreserving
    (measurePreserving_gaussianProductMix (n := n) ρ σ hrotation)
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmem

/-- Actual section integrability follows from joint L²/L¹ and Fubini. -/
theorem ae_integrable_gaussianProductMix (ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (hf : MemLp f 2 (GaussianFin.γFin n)) :
    ∀ᵐ x ∂GaussianFin.γFin n,
      Integrable (fun y => f (GaussianFin.mixCLM (n := n) ρ σ (x, y)))
        (GaussianFin.γFin n) :=
  (integrable_gaussianProductMix ρ σ hrotation hf).prod_right_ae

/-- The carrier semigroup applied to the L² representative equals the raw integral a.e. -/
theorem ouSemigroupFinLp_toLp_ae (t : ℝ) (ht : 0 ≤ t)
    (hf : MemLp f 2 (GaussianFin.γFin n)) :
    (GaussianFin.ouSemigroupFinLp t (hf.toLp f) : (Fin n → ℝ) → ℝ)
      =ᵐ[GaussianFin.γFin n] GaussianFin.ouSemigroupFin t f :=
  (GaussianFin.ouSemigroupFinLp_coeFn_ae t ht (hf.toLp f)).trans
    (GaussianFin.ouSemigroupFin_ae_eq_of_aeEq t ht hf.coeFn_toLp)

/-- Constant-one L²-to-Lᵖ bound for raw finite-product OU integrals at positive time. -/
theorem eLpNorm_ouSemigroupFin_le (t p : ℝ) (ht : 0 < t) (hp : 2 ≤ p)
    (hpt : p ≤ 1 + Real.exp (2 * t)) (hf : MemLp f 2 (GaussianFin.γFin n)) :
    eLpNorm (GaussianFin.ouSemigroupFin t f) (ENNReal.ofReal p) (GaussianFin.γFin n)
      ≤ eLpNorm f 2 (GaussianFin.γFin n) := by
  have hinput : MemLp (hf.toLp f : (Fin n → ℝ) → ℝ) (ENNReal.ofReal 2)
      (GaussianFin.stdGaussianFin_dirichletMarkovSemigroup n).μ := by
    change MemLp (hf.toLp f : (Fin n → ℝ) → ℝ) (ENNReal.ofReal 2) (GaussianFin.γFin n)
    norm_num
    exact Lp.memLp (hf.toLp f)
  have hcarrier := (GaussianFin.stdGaussianFin_isHypercontractive n).2
    2 p t (by norm_num) hp ht (by norm_num; exact hpt) (hf.toLp f) hinput
  norm_num only [ENNReal.ofReal_ofNat] at hcarrier
  change eLpNorm (GaussianFin.ouSemigroupFinLp t (hf.toLp f) : (Fin n → ℝ) → ℝ)
    (ENNReal.ofReal p) (GaussianFin.γFin n) ≤
      eLpNorm (hf.toLp f : (Fin n → ℝ) → ℝ) 2 (GaussianFin.γFin n) at hcarrier
  have houtput := ouSemigroupFinLp_toLp_ae t ht.le hf
  rw [eLpNorm_congr_ae houtput, eLpNorm_congr_ae hf.coeFn_toLp] at hcarrier
  simpa using hcarrier

/-- Output Lᵖ integrability is a consequence of the finite norm bound. -/
theorem memLp_ouSemigroupFin (t p : ℝ) (ht : 0 < t) (hp : 2 ≤ p)
    (hpt : p ≤ 1 + Real.exp (2 * t)) (hf : MemLp f 2 (GaussianFin.γFin n)) :
    MemLp (GaussianFin.ouSemigroupFin t f) (ENNReal.ofReal p) (GaussianFin.γFin n) :=
  lt_of_le_of_lt (eLpNorm_ouSemigroupFin_le t p ht hp hpt hf) hf.eLpNorm_lt_top

/-- The positive-correlation change of variables to OU time, with all constants exact. -/
theorem gaussianProductMehler_eq_ouSemigroupFin (ρ : ℝ) (hρ : 0 < ρ)
    (_hρlt : ρ < 1) :
    gaussianProductMehler ρ f = GaussianFin.ouSemigroupFin (-Real.log ρ) f := by
  have he : Real.exp (-(-Real.log ρ)) = ρ := by
    simp only [neg_neg, Real.exp_log hρ]
  have he2 : Real.exp (-2 * (-Real.log ρ)) = ρ ^ 2 := by
    rw [show -2 * (-Real.log ρ) = -(-Real.log ρ) + -(-Real.log ρ) by ring,
      Real.exp_add, he, pow_two]
  funext x
  unfold gaussianProductMehler GaussianFin.ouSemigroupFin
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  apply congrArg f
  unfold GaussianFin.ouShiftFin
  rw [he, he2]
  rfl

/-- Real-exponent hypercontractivity for actual finite-product Mehler averages,
including exponent two, at interior positive correlation. -/
theorem eLpNorm_gaussianProductMehler_le_of_pos (ρ p : ℝ) (hρ : 0 < ρ)
    (hρlt : ρ < 1) (hp : 2 ≤ p) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (hf : MemLp f 2 (GaussianFin.γFin n)) :
    eLpNorm (gaussianProductMehler ρ f) (ENNReal.ofReal p) (GaussianFin.γFin n)
      ≤ eLpNorm f 2 (GaussianFin.γFin n) := by
  let t := -Real.log ρ
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hρ hρlt)
  have he : Real.exp (-t) = ρ := by simp [t, Real.exp_log hρ]
  have he2 : Real.exp (2 * t) * ρ ^ 2 = 1 := by
    rw [← he, pow_two, ← Real.exp_add, ← Real.exp_add]
    rw [show 2 * t + (-t + -t) = 0 by ring, Real.exp_zero]
  have hpt : p ≤ 1 + Real.exp (2 * t) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hρ)).mp
    nlinarith [hρp, he2]
  rw [gaussianProductMehler_eq_ouSemigroupFin ρ hρ hρlt]
  exact eLpNorm_ouSemigroupFin_le t p ht hp hpt hf

theorem memLp_gaussianProductMehler_of_pos (ρ p : ℝ) (hρ : 0 < ρ)
    (hρlt : ρ < 1) (hp : 2 ≤ p) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (hf : MemLp f 2 (GaussianFin.γFin n)) :
    MemLp (gaussianProductMehler ρ f) (ENNReal.ofReal p) (GaussianFin.γFin n) :=
  lt_of_le_of_lt (eLpNorm_gaussianProductMehler_le_of_pos ρ p hρ hρlt hp hρp hf)
    hf.eLpNorm_lt_top

end FiniteProduct

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The continuous linear coordinate equivalence from the finite product carrier. -/
def gaussianCoordinateEquiv (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ) ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.trans
    e.symm.toContinuousLinearEquiv

/-- The finite-product carrier is transported to Mathlib's actual standard Gaussian. -/
theorem measurePreserving_gaussianCoordinateEquiv
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (gaussianCoordinateEquiv e) (GaussianFin.γFin n) (stdGaussian E) := by
  refine ⟨(gaussianCoordinateEquiv e).continuous.measurable, ?_⟩
  change (GaussianFin.γFin n).map (e.symm ∘ WithLp.toLp 2) = stdGaussian E
  rw [← Measure.map_map e.symm.continuous.measurable (by fun_prop)]
  rw [GaussianFin.γFin, Gaussian1D.γ, map_pi_eq_stdGaussian, stdGaussian_map]

theorem measurePreserving_gaussianCoordinateEquiv_symm
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (gaussianCoordinateEquiv e).symm (stdGaussian E) (GaussianFin.γFin n) := by
  have h : MeasurePreserving (gaussianCoordinateEquiv e).toHomeomorph.toMeasurableEquiv
      (GaussianFin.γFin n) (stdGaussian E) := measurePreserving_gaussianCoordinateEquiv e
  exact h.symm

/-- Basis-independent preservation of standard Gaussian law by an orthogonal mix. -/
theorem measurePreserving_gaussianMix (ρ σ : ℝ) (hrotation : ρ ^ 2 + σ ^ 2 = 1) :
    MeasurePreserving (fun z : E × E => ρ • z.1 + σ • z.2)
      ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let T := gaussianCoordinateEquiv e
  have hi := measurePreserving_gaussianCoordinateEquiv_symm e
  have h := (measurePreserving_gaussianCoordinateEquiv e).comp
    ((measurePreserving_gaussianProductMix ρ σ hrotation).comp (hi.prod hi))
  convert h using 1
  funext z
  simp only [Function.comp_def, Prod.map, GaussianFin.mixCLM_apply]
  change ρ • z.1 + σ • z.2 = T (ρ • T.symm z.1 + σ • T.symm z.2)
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual Gaussian Mehler averaging, including vector-valued inputs. -/
def gaussianMehler (ρ : ℝ) (f : E → F) (g : E) : F :=
  ∫ y, f (ρ • g + Real.sqrt (1 - ρ ^ 2) • y) ∂stdGaussian E

/-- The coordinate substitution for raw Mehler integrals is unconditional: it
uses a measurable embedding, so it does not assume section integrability. -/
theorem gaussianMehler_coordinate (ρ : ℝ) (f : E → F)
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    gaussianMehler ρ f (gaussianCoordinateEquiv e x) =
      gaussianProductMehler ρ (f ∘ gaussianCoordinateEquiv e) x := by
  have h := (measurePreserving_gaussianCoordinateEquiv e).integral_comp
    (gaussianCoordinateEquiv e).toHomeomorph.measurableEmbedding
    (fun y => f (ρ • gaussianCoordinateEquiv e x + Real.sqrt (1 - ρ ^ 2) • y))
  unfold gaussianMehler gaussianProductMehler
  rw [← h]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_def, map_add, map_smul]

omit [NormedSpace ℝ F] in
/-- A genuinely integrable joint Mehler integrand, for any real normed target. -/
theorem integrable_gaussianMehler_mix (ρ : ℝ) (hρ : |ρ| ≤ 1)
    {f : E → F} (hf : MemLp f 2 (stdGaussian E)) :
    Integrable (fun z : E × E => f (ρ • z.1 + Real.sqrt (1 - ρ ^ 2) • z.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hsq : ρ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq.mpr (show |ρ| ≤ |(1 : ℝ)| by simpa using hρ))
  have hrotation : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (hf.comp_measurePreserving (measurePreserving_gaussianMix ρ _ hrotation))

omit [NormedSpace ℝ F] in
/-- Actual vector-valued sections are integrable almost everywhere. -/
theorem ae_integrable_gaussianMehler_section (ρ : ℝ) (hρ : |ρ| ≤ 1)
    {f : E → F} (hf : MemLp f 2 (stdGaussian E)) :
    ∀ᵐ g ∂stdGaussian E,
      Integrable (fun y => f (ρ • g + Real.sqrt (1 - ρ ^ 2) • y)) (stdGaussian E) :=
  (integrable_gaussianMehler_mix ρ hρ hf).prod_right_ae

theorem aestronglyMeasurable_gaussianMehler (ρ : ℝ) (hρ : |ρ| ≤ 1)
    {f : E → F} (hf : MemLp f 2 (stdGaussian E)) :
    AEStronglyMeasurable (gaussianMehler ρ f) (stdGaussian E) :=
  (integrable_gaussianMehler_mix ρ hρ hf).aestronglyMeasurable.integral_prod_right'

/-- Transport of the finite-product norm and membership statements to the
actual Gaussian measure, at every real exponent at least two. -/
theorem gaussianMehler_hypercontractive_of_pos (ρ p : ℝ) (hρ : 0 < ρ)
    (hρlt : ρ < 1) (hp : 2 ≤ p) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    {f : E → ℝ} (hf : MemLp f 2 (stdGaussian E)) :
    MemLp (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E)
        ≤ eLpNorm f 2 (stdGaussian E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let T := gaussianCoordinateEquiv e
  have hT := measurePreserving_gaussianCoordinateEquiv e
  have hTi := measurePreserving_gaussianCoordinateEquiv_symm e
  have hinput : MemLp (f ∘ T) 2 (GaussianFin.γFin (Module.finrank ℝ E)) :=
    hf.comp_measurePreserving hT
  have hfinite := memLp_gaussianProductMehler_of_pos ρ p hρ hρlt hp hρp hinput
  have heq : gaussianProductMehler ρ (f ∘ T) ∘ T.symm = gaussianMehler ρ f := by
    funext g
    rw [Function.comp_apply, ← gaussianMehler_coordinate ρ f e]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have houtput : MemLp (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E) := by
    have h := hfinite.comp_measurePreserving hTi
    rwa [heq] at h
  refine ⟨houtput, ?_⟩
  have hbound := eLpNorm_gaussianProductMehler_le_of_pos ρ p hρ hρlt hp hρp hinput
  rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hT] at hbound
  rw [← eLpNorm_comp_measurePreserving houtput.aestronglyMeasurable hT]
  have heq' : gaussianMehler ρ f ∘ T = gaussianProductMehler ρ (f ∘ T) := by
    funext x
    exact gaussianMehler_coordinate ρ f e x
  rw [heq']
  exact hbound

omit [BorelSpace E] in
@[simp] theorem gaussianMehler_zero (f : E → F) :
    gaussianMehler 0 f = fun _ => ∫ y, f y ∂stdGaussian E := by
  funext g
  simp [gaussianMehler]

omit [BorelSpace E] in
@[simp] theorem gaussianMehler_one [CompleteSpace F] (f : E → F) : gaussianMehler 1 f = f := by
  funext g
  simp [gaussianMehler]

omit [BorelSpace E] in
/-- Negative correlation reflects the output argument; no measurable input
hypothesis is needed for this exact raw integral identity. -/
theorem gaussianMehler_neg (ρ : ℝ) (f : E → F) :
    gaussianMehler (-ρ) f = fun g => gaussianMehler ρ f (-g) := by
  funext g
  unfold gaussianMehler
  simp only [neg_sq, smul_neg, neg_smul]

/-- Scalar hypercontractivity on the full closed correlation interval,
including zero/identity/reflection and every real exponent at least two. -/
theorem gaussianMehler_hypercontractive_scalar (ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    {f : E → ℝ} (hf : MemLp f 2 (stdGaussian E)) :
    MemLp (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E)
        ≤ eLpNorm f 2 (stdGaussian E) := by
  have hpnz : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hzero : eLpNorm (gaussianMehler 0 f) (ENNReal.ofReal p) (stdGaussian E)
      ≤ eLpNorm f 2 (stdGaussian E) := by
    rw [gaussianMehler_zero, eLpNorm_const' _ hpnz ENNReal.ofReal_ne_top]
    simp only [measure_univ, ENNReal.one_rpow, mul_one]
    calc
      ‖∫ y, f y ∂stdGaussian E‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂stdGaussian E :=
        enorm_integral_le_lintegral_enorm f
      _ = eLpNorm f 1 (stdGaussian E) :=
        (eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable).symm
      _ ≤ eLpNorm f 2 (stdGaussian E) := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  by_cases hρzero : ρ = 0
  · subst ρ
    exact ⟨lt_of_le_of_lt hzero hf.eLpNorm_lt_top, hzero⟩
  have hpositive : ∀ r : ℝ, 0 < r → r ≤ 1 → (p - 1) * r ^ 2 ≤ 1 →
      MemLp (gaussianMehler r f) (ENNReal.ofReal p) (stdGaussian E) ∧
        eLpNorm (gaussianMehler r f) (ENNReal.ofReal p) (stdGaussian E)
          ≤ eLpNorm f 2 (stdGaussian E) := by
    intro r hr hrle hrp
    rcases hrle.eq_or_lt with hrone | hrlt
    · subst r
      have hpeq : p = 2 := by nlinarith [hrp]
      subst p
      simp only [gaussianMehler_one, ENNReal.ofReal_ofNat]
      exact ⟨hf, le_rfl⟩
    · exact gaussianMehler_hypercontractive_of_pos r p hr hrlt hp hrp hf
  rcases lt_or_gt_of_ne hρzero with hρneg | hρpos
  · obtain ⟨hmem, hbound⟩ := hpositive (-ρ) (by linarith)
      (by simpa only [abs_of_neg hρneg] using hρ) (by simpa only [neg_sq] using hρp)
    have heq : gaussianMehler ρ f = fun g => gaussianMehler (-ρ) f (-g) := by
      simpa only [neg_neg] using gaussianMehler_neg (-ρ) f
    have hnorm := eLpNorm_gaussian_reflection (gaussianMehler (-ρ) f)
      (ENNReal.ofReal p) hmem.aestronglyMeasurable
    rw [← heq] at hnorm
    refine ⟨?_, hnorm.trans_le hbound⟩
    exact lt_of_le_of_lt (hnorm.trans_le hbound) hf.eLpNorm_lt_top
  · exact hpositive ρ hρpos (le_trans (le_abs_self ρ) hρ) hρp

/-- Dimension-free hypercontractivity for actual Mehler integrals with any
real Banach target. Scalar norm domination gives the same constant one. -/
theorem gaussianMehler_hypercontractive [CompleteSpace F] (ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    {f : E → F} (hf : MemLp f 2 (stdGaussian E)) :
    MemLp (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E)
        ≤ eLpNorm f 2 (stdGaussian E) := by
  have hscalar := (gaussianMehler_hypercontractive_scalar ρ p hp hρ hρp hf.norm).2
  rw [eLpNorm_norm f hf.aestronglyMeasurable] at hscalar
  have hdom : eLpNorm (gaussianMehler ρ f) (ENNReal.ofReal p) (stdGaussian E)
      ≤ eLpNorm (gaussianMehler ρ (fun g => ‖f g‖)) (ENNReal.ofReal p) (stdGaussian E) := by
    apply eLpNorm_mono_ae_real (aestronglyMeasurable_gaussianMehler ρ hρ hf)
    filter_upwards with g
    exact norm_integral_le_integral_norm
      (fun y => f (ρ • g + Real.sqrt (1 - ρ ^ 2) • y))
  have hbound := hdom.trans hscalar
  exact ⟨lt_of_le_of_lt hbound hf.eLpNorm_lt_top, hbound⟩

end Coordinates

end

end SqrtDiffusion.Posterior
