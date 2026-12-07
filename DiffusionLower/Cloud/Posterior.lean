import DiffusionLower.Cloud.CondPoincare
import DiffusionLower.Cloud.SmallBall

/-!
# The reference posterior is a conditioned Gaussian

Source: `main_lower.tex`, Lemma `lem:reference-posterior`:
`μ_{t,x} = N(x/(1+t), σ_t² I_m)(· ∣ A)` with `σ_t² = t/(1+t)`.

The posterior of `Y ∼ ρ` given `Y + √t G = x` is `ρ` tilted by the Gaussian
log-likelihood.  Completing the square turns that tilt of a conditioned Gaussian
into a conditioned Gaussian again, which is what lets the convex-domain
Poincaré and covariance bounds of `Cloud/CondPoincare.lean` apply to it.
-/

open MeasureTheory ProbabilityTheory Metric
open OAI.LeanBlast.KLS
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-- The posterior mean parameter `x/(1+t)` of `lem:reference-posterior`. -/
noncomputable def postCenter (t : ℝ) (x : Euc m) : Euc m := (1 + t)⁻¹ • x

/-- The posterior scale `σ_t = √(t/(1+t))`. -/
noncomputable def postScale (t : ℝ) : ℝ := Real.sqrt (t / (1 + t))

theorem postScale_pos {t : ℝ} (ht : 0 < t) : 0 < postScale t := by
  rw [postScale]
  exact Real.sqrt_pos.2 (by positivity)

theorem postScale_sq {t : ℝ} (ht : 0 < t) : postScale t ^ 2 = t / (1 + t) := by
  rw [postScale, Real.sq_sqrt]
  positivity

/-- The posterior of `Y ∼ ρ` given `Y + √t G = x`: the reference tilted by the
Gaussian log-likelihood, `eq:reference-likelihood`. -/
noncomputable def posterior (m : ℕ) (t : ℝ) (x : Euc m) : Measure (Euc m) :=
  (reference m).tilted (fun y => -‖x - y‖ ^ 2 / (2 * t))

/-- **Completing the square.**  The standard Gaussian weight times the Gaussian
likelihood is the weight of `N(x/(1+t), σ_t² I)`, up to a factor independent of
`y`. -/
theorem gauss_likelihood_square {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    -‖y‖ ^ 2 / 2 + -‖x - y‖ ^ 2 / (2 * t)
      = -(‖x‖ ^ 2 / (2 * (1 + t))) + -gaussPotential (postCenter t x) (postScale t) y := by
  have h1 : (1 : ℝ) + t ≠ 0 := by positivity
  have ht' : t ≠ 0 := ne_of_gt ht
  rw [gaussPotential, postScale_sq ht, postCenter]
  simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + t)⁻¹), real_inner_comm y x]
  field_simp
  ring

/-! ### Both measures are the same ratio of Gaussian ball integrals -/

private theorem exp_likelihood_eq {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    SqrtDiffusion.Channel.gaussianConstant (Fin m) * Real.exp (-‖y‖ ^ 2 / 2)
        * Real.exp (-‖x - y‖ ^ 2 / (2 * t))
      = (SqrtDiffusion.Channel.gaussianConstant (Fin m)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
        * Real.exp (-gaussPotential (postCenter t x) (postScale t) y) := by
  rw [mul_assoc, ← Real.exp_add, gauss_likelihood_square ht x y, Real.exp_add]
  ring

/-- The likelihood integral against the standard Gaussian, restricted to a set. -/
private theorem setIntegral_gaussian_exp {t : ℝ} (ht : 0 < t) (x : Euc m)
    {S : Set (Euc m)} (hS : MeasurableSet S) :
    (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂stdGaussian (Euc m))
      = (SqrtDiffusion.Channel.gaussianConstant (Fin m)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
        * ∫ y in S, Real.exp (-gaussPotential (postCenter t x) (postScale t) y) := by
  rw [← integral_indicator hS, SqrtDiffusion.Channel.integral_stdGaussian_density,
    ← integral_indicator hS, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with y
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
    exact exp_likelihood_eq ht x y
  · simp [Set.indicator_of_notMem hy]

/-- The likelihood integral against the reference, restricted to a set. -/
private theorem setIntegral_reference_exp {t : ℝ} (ht : 0 < t) (x : Euc m)
    {S : Set (Euc m)} (hS : MeasurableSet S) :
    (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ((stdGaussian (Euc m)) (publicBall m)).toReal⁻¹
        * ((SqrtDiffusion.Channel.gaussianConstant (Fin m)
            * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))))
          * ∫ y in publicBall m ∩ S,
              Real.exp (-gaussPotential (postCenter t x) (postScale t) y)) := by
  have hres : (reference m).restrict S
      = ((stdGaussian (Euc m)) (publicBall m))⁻¹
        • (stdGaussian (Euc m)).restrict (publicBall m ∩ S) := by
    rw [reference, ProbabilityTheory.cond, Measure.restrict_smul,
      Measure.restrict_restrict hS, Set.inter_comm]
  rw [← setIntegral_gaussian_exp ht x (measurableSet_publicBall m |>.inter hS)]
  rw [show (∫ y in S, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂((reference m).restrict S) from rfl,
    hres, integral_smul_measure]
  simp [ENNReal.toReal_inv]

/-- The posterior's mass of a set, as a ratio of Gaussian ball integrals. -/
theorem posterior_apply {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m)
    {s : Set (Euc m)} (hs : MeasurableSet s) :
    posterior m t x s
      = ENNReal.ofReal
          ((∫ y in publicBall m ∩ s,
              Real.exp (-gaussPotential (postCenter t x) (postScale t) y))
            / ballWeight (postCenter t x) (postScale t) (3 * Real.sqrt m)) := by
  have hball : publicBall m = closedBall (0 : Euc m) (3 * Real.sqrt m) := rfl
  have hRpos : (0 : ℝ) < 3 * Real.sqrt m := by
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    linarith
  have hprobRef : IsProbabilityMeasure (reference m) := isProbabilityMeasure_reference hm
  have hgA : (0 : ℝ) < ((stdGaussian (Euc m)) (publicBall m)).toReal := by
    have h := half_le_gaussian_publicBall hm
    rw [Measure.real] at h
    linarith
  have hc1 : ((stdGaussian (Euc m)) (publicBall m)).toReal⁻¹ ≠ 0 := by positivity
  set D : ℝ := SqrtDiffusion.Channel.gaussianConstant (Fin m)
      * Real.exp (-(‖x‖ ^ 2 / (2 * (1 + t)))) with hD
  have hD0 : 0 < D := by
    rw [hD]
    have := SqrtDiffusion.Channel.gaussianConstant_pos (ι := Fin m)
    positivity
  rw [posterior, tilted_apply_eq_ofReal_integral _ s]
  rw [integral_div, setIntegral_reference_exp ht x hs]
  rw [show (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m))
      = ∫ y in Set.univ, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ∂(reference m) by
    rw [Measure.restrict_univ]]
  rw [setIntegral_reference_exp ht x MeasurableSet.univ, Set.inter_univ]
  congr 1
  rw [ballWeight, ← hball, mul_div_mul_left _ _ hc1, mul_div_mul_left _ _ hD0.ne']

/-- The conditioned Gaussian's mass of a set, as the same ratio. -/
theorem ballCond_apply {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    {s : Set (Euc m)} (hs : MeasurableSet s) :
    ballCond c σ R s
      = ENNReal.ofReal
          ((∫ y in closedBall (0 : Euc m) R ∩ s, Real.exp (-gaussPotential c σ y))
            / ballWeight c σ R) := by
  have hZ : 0 < potentialPartition (gaussPotential c σ) :=
    potentialPartition_pos (integrable_exp_neg_gaussPotential hσ c)
  have hW : 0 < ballWeight c σ R := ballWeight_pos hσ hR c
  have hmeasA : MeasurableSet (closedBall (0 : Euc m) R) := measurableSet_closedBall
  have hmass : ∀ T : Set (Euc m), MeasurableSet T →
      (potentialMeasure (gaussPotential c σ)) T
        = ENNReal.ofReal ((∫ y in T, Real.exp (-gaussPotential c σ y))
            / potentialPartition (gaussPotential c σ)) := by
    intro T hT
    rw [potentialMeasure, tilted_apply_eq_ofReal_integral _ T, integral_div]
    rfl
  rw [ballCond_eq, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    hmass _ (hs.inter hmeasA), hmass _ hmeasA, Set.inter_comm s]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ballWeight]
  field_simp

/-- **Lemma `lem:reference-posterior`:** the reference posterior is the Gaussian
`N(x/(1+t), σ_t² I)` conditioned to the public ball. -/
theorem posterior_eq_ballCond {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m) :
    posterior m t x
      = ballCond (postCenter t x) (postScale t) (3 * Real.sqrt m) := by
  have hRpos : (0 : ℝ) < 3 * Real.sqrt m := by
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    linarith
  refine Measure.ext fun s hs => ?_
  rw [posterior_apply ht hm x hs, ballCond_apply (postScale_pos ht) hRpos _ hs,
    show publicBall m = closedBall (0 : Euc m) (3 * Real.sqrt m) from rfl]

/-! ### The posterior bounds of `eq:posterior-poincare` -/

theorem isProbabilityMeasure_posterior {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m) :
    IsProbabilityMeasure (posterior m t x) := by
  have hRpos : (0 : ℝ) < 3 * Real.sqrt m := by
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    linarith
  rw [posterior_eq_ballCond ht hm x]
  exact isProbabilityMeasure_ballCond (postScale_pos ht) hRpos _

/-- **`eq:posterior-poincare`, first half:** `Var_{μ_{t,x}} f ≤ σ_t² E|∇f|²`. -/
theorem variance_le_posterior {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x : Euc m)
    {f : Euc m → ℝ} (hf : IsTestFunction f) :
    variance (posterior m t x) f
      ≤ (t / (1 + t)) * dirichletEnergy (posterior m t x) f := by
  have hRpos : (0 : ℝ) < 3 * Real.sqrt m := by
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    linarith
  rw [posterior_eq_ballCond ht hm x, ← postScale_sq ht]
  exact variance_le_ballCond (postScale_pos ht) hRpos _ hf

/-- **`eq:posterior-poincare`, second half:** `Cov_{μ_{t,x}}(Y) ⪯ σ_t² I_m`. -/
theorem covariance_le_posterior {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (x v : Euc m) :
    variance (posterior m t x) (fun y => ⟪v, y⟫) ≤ (t / (1 + t)) * ‖v‖ ^ 2 := by
  have hRpos : (0 : ℝ) < 3 * Real.sqrt m := by
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    linarith
  rw [posterior_eq_ballCond ht hm x, ← postScale_sq ht]
  exact covariance_le_ballCond (postScale_pos ht) hRpos _ v

end DiffusionLower.Cloud
