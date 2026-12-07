import SqrtDiffusion.Posterior.TiltConditioningGaussianMoments

/-! # Dimension-free Gaussian projection moments of the conditioning likelihood -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

theorem tiltConditioningLikelihoodWeight_pos (t : ℝ) (β g u : EuclideanSpace ℝ ι) :
    0 < tiltConditioningLikelihoodWeight t β g u := by
  unfold tiltConditioningLikelihoodWeight gaussianExponential
  positivity

/-- Exact actual-Gaussian Lq membership and norm, retaining the negative quadratic term. -/
theorem tiltConditioningLikelihoodWeight_memLp_norm (t q : ℝ) (hq : 0 < q)
    (β u : EuclideanSpace ℝ ι) :
    MemLp (fun g => tiltConditioningLikelihoodWeight t β g u) (ENNReal.ofReal q)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => tiltConditioningLikelihoodWeight t β g u) (ENNReal.ofReal q)
        (stdGaussian (EuclideanSpace ℝ ι)) =
        ENNReal.ofReal (Real.exp (t ^ 2 * (q - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * ⟪β, u⟫)) := by
  have hn (g : EuclideanSpace ℝ ι) : ‖tiltConditioningLikelihoodWeight t β g u‖ =
      tiltConditioningLikelihoodWeight t β g u :=
    Real.norm_of_nonneg (tiltConditioningLikelihoodWeight_pos t β g u).le
  have hm : MemLp (fun g => tiltConditioningLikelihoodWeight t β g u) (ENNReal.ofReal q)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    apply (integrable_norm_rpow_iff (by unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq.le, hn] using
      integrable_tiltConditioningLikelihoodWeight_rpow t q β u
  refine ⟨hm, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hq))
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq.le]
  simp_rw [hn]
  rw [integral_tiltConditioningLikelihoodWeight_rpow, ← Real.exp_mul]
  congr 1
  field_simp

/-- Holder at 2p controls a fixed Gaussian projection times the actual anchored likelihood. -/
theorem tiltConditioningGaussianProjection_memLp_bound (t p : ℝ) (hp : 2 ≤ p)
    (β u : EuclideanSpace ℝ ι) :
    MemLp (fun g => ⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.sqrt (2 * p) * ‖u‖ *
          Real.exp (t ^ 2 * (2 * p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * ⟪β, u⟫)) := by
  have hp0 : 0 < p := by linarith
  have : (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hu := gaussianProjection_memLp_bound (2 * p) (by linarith) u
  have hw := tiltConditioningLikelihoodWeight_memLp_norm t (2 * p) (by positivity) β u
  have hm : MemLp (fun g => ⟪u, g⟫ * tiltConditioningLikelihoodWeight t β g u)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hu.1.mul hw.1
  have hb : eLpNorm (fun g => ⟪u, g⟫ * tiltConditioningLikelihoodWeight t β g u)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * ‖u‖ *
        Real.exp (t ^ 2 * (2 * p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * ⟪β, u⟫)) := by
    calc
      _ ≤ eLpNorm (fun g => ⟪u, g⟫) (ENNReal.ofReal (2 * p)) (stdGaussian (EuclideanSpace ℝ ι)) *
          eLpNorm (fun g => tiltConditioningLikelihoodWeight t β g u) (ENNReal.ofReal (2 * p))
            (stdGaussian (EuclideanSpace ℝ ι)) :=
        eLpNorm_smul_le_mul_eLpNorm hu.1.aestronglyMeasurable hw.1.aestronglyMeasurable
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * p - 1) * ‖u‖) *
          ENNReal.ofReal (Real.exp (t ^ 2 * (2 * p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * ⟪β, u⟫)) := by
        rw [hw.2]
        gcongr
        exact hu.2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        linarith
  simpa only [real_inner_comm] using And.intro hm hb

/-- Genuine integrability and a raw p-th moment bound for the Gaussian projection likelihood. -/
theorem integral_norm_rpow_tiltConditioningGaussianProjection_le (t p : ℝ) (hp : 2 ≤ p)
    (β u : EuclideanSpace ℝ ι) :
    Integrable (fun g => ‖⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u‖ ^ p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ g, ‖⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u‖ ^ p
        ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
        (Real.sqrt (2 * p) * ‖u‖) ^ p *
          Real.exp (t ^ 2 * p * (2 * p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, u⟫) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hm, hb⟩ := tiltConditioningGaussianProjection_memLp_bound t p hp β u
  have hi : Integrable (fun g => ‖⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (integrable_norm_rpow_iff hm.aestronglyMeasurable
        (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) ENNReal.ofReal_ne_top).mpr hm
  refine ⟨hi, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le] at hb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hpow := Real.rpow_le_rpow (by positivity) hreal hp0.le
  rw [Real.rpow_inv_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) hp0.ne',
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul] at hpow
  convert hpow using 1; congr 2; ring

/-- The projection Holder exponent is absorbed without any norm of the Gaussian vector. -/
theorem tiltConditioningGaussianProjection_exponent_le (t p c : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r u : EuclideanSpace ℝ ι) :
    t ^ 2 * p * (2 * p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, u⟫ ≤
      c / 4 * eulerTiltStatistic r u + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c := by
  have hin : t ^ 2 * p * ⟪β, u⟫ ≤ t ^ 2 * p * ‖β‖ * ‖u‖ := by
    have h := mul_le_mul_of_nonneg_left
      ((le_abs_self ⟪β, u⟫).trans (abs_real_inner_le_norm β u))
      (show 0 ≤ t ^ 2 * p by positivity)
    nlinarith
  have hcoef : t ^ 2 * p * (2 * p - 1) / 2 ≤ c / 8 := by
    have ht : 0 ≤ t ^ 2 * p := by positivity
    nlinarith
  have hconst : c * (2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c) = 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 := by
    field_simp
  have hy : t ^ 2 * p * ‖β‖ * ‖u‖ ≤ c / 8 * ‖u‖ ^ 2 + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c := by
    apply (mul_le_mul_iff_left₀ hc).mp
    nlinarith [sq_nonneg (c * ‖u‖ / 4 - t ^ 2 * p * ‖β‖)]
  have hnorm : ‖u‖ ^ 2 ≤ eulerTiltStatistic r u := le_add_of_nonneg_right (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_left hnorm (show 0 ≤ c / 4 by positivity)]

theorem integral_norm_rpow_tiltConditioningGaussianProjection_le_statistic (t p c : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r u : EuclideanSpace ℝ ι) :
    (∫ g, ‖⟪g, u⟫ * tiltConditioningLikelihoodWeight t β g u‖ ^ p
      ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      (Real.sqrt (2 * p) * ‖u‖) ^ p *
        Real.exp (c / 4 * eulerTiltStatistic r u + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c) := by
  apply (integral_norm_rpow_tiltConditioningGaussianProjection_le t p hp β u).2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  exact Real.exp_le_exp.mpr (tiltConditioningGaussianProjection_exponent_le t p c hp hc hsmall β r u)

end SqrtDiffusion.Posterior
