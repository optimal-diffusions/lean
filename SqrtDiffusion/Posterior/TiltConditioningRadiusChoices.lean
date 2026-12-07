import SqrtDiffusion.Posterior.TiltConditioningRadius
import SqrtDiffusion.Posterior.ExponentialMoments

/-! Explicit fixed precision choices and polynomial absorption for actual conditioning radius ledgers. -/
noncomputable section
namespace SqrtDiffusion.Posterior

/-- Precision is chosen after the fixed radius coefficient, independently of all data. -/
def conditioningPrecisionThreshold (c C : ℝ) : ℝ :=
  min 1 (min (c / 32) (min (1 / (192 * C)) ((1 / (128 * C)) ^ 2)))

theorem conditioningPrecisionThreshold_pos {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    0 < conditioningPrecisionThreshold c C := by unfold conditioningPrecisionThreshold; positivity

/-- The explicit threshold controls the logarithmically enlarged radius with slack. -/
theorem conditioningPrecisionThreshold_radius_small {c C : ℝ} (_hc : 0 < c) (hC : 1 ≤ C) :
    C * (3 * conditioningPrecisionThreshold c C / 2 +
      2 * Real.sqrt (conditioningPrecisionThreshold c C)) ≤ 3 / 128 := by
  let ε := conditioningPrecisionThreshold c C
  have hC₀ : 0 < C := by linarith
  have heps : ε ≤ 1 / (192 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsquare : ε ≤ (1 / (128 * C)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : Real.sqrt ε ≤ 1 / (128 * C) :=
    (Real.sqrt_le_left (by positivity)).2 hsquare
  have hepsC := mul_le_mul_of_nonneg_left heps hC₀.le
  have hsC := mul_le_mul_of_nonneg_left hs hC₀.le
  have heq1 : C * (1 / (192 * C)) = 1 / 192 := by field_simp
  have heq2 : C * (1 / (128 * C)) = 1 / 128 := by field_simp
  rw [heq1] at hepsC
  rw [heq2] at hsC
  change C * (3 * ε / 2 + 2 * Real.sqrt ε) ≤ _
  nlinarith

/-- Genuine fine precision simultaneously discharges a<=1, the Gaussian order check,
and the bounded radius precision. No lower positive precision bound is required. -/
theorem conditioningPrecisionThreshold_discharge {c C D p a : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c C) :
    a ≤ 1 ∧ a * p ^ 2 ≤ c / 32 ∧
      a * p * conditioningFineRadiusSq C D p a ≤ 1 / 32 := by
  have hD₀ : 0 ≤ D := by linarith
  have hp₀ : 0 ≤ p := by linarith
  have hεone : conditioningPrecisionThreshold c C ≤ 1 := min_le_left _ _
  have hεc : conditioningPrecisionThreshold c C ≤ c / 32 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hap : a * p ^ 2 ≤ a * p ^ 2 * D := by
    have h := mul_nonneg (show 0 ≤ a * p ^ 2 by positivity) (show 0 ≤ D - 1 by linarith)
    nlinarith
  have haap : a ≤ a * p ^ 2 := by nlinarith [sq_nonneg (p - 1)]
  have haone : a ≤ 1 := haap.trans (hap.trans (hprec.trans hεone))
  refine ⟨haone, hap.trans (hprec.trans hεc), ?_⟩
  exact (conditioningFineRadiusSq_precision_le (by linarith) hD hp ha haone hprec).trans
    ((conditioningPrecisionThreshold_radius_small hc hC).trans (by norm_num))

/-- The slack needed to absorb a quadratic polynomial tail prefactor. -/
def conditioningPolynomialConstant (c : ℝ) : ℝ := 4 * (16 / c) ^ 2

theorem conditioningPolynomialConstant_pos {c : ℝ} (hc : 0 < c) :
    0 < conditioningPolynomialConstant c := by unfold conditioningPolynomialConstant; positivity

/-- A polynomial in the actual radius squared costs only c/8 of its exponential decay. -/
theorem conditioning_polynomial_slack {c x K : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    (1 + x) ^ 2 * Real.exp (K - c * x / 2) ≤
      conditioningPolynomialConstant c * Real.exp (K - 3 * c * x / 8) := by
  have hx₀ : 0 ≤ x := by linarith
  have hpoly := pow_le_momentFactor_exp hx₀ (show 0 < c / 8 by positivity) 2
  norm_num only [Nat.cast_ofNat] at hpoly
  have hf : momentFactor 2 (c / 8) = (16 / c) ^ 2 := by
    unfold momentFactor
    rw [Real.rpow_two]
    congr 1
    field_simp
    norm_num
  rw [hf] at hpoly
  have hsmall : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  calc
    _ ≤ (4 * x ^ 2) * Real.exp (K - c * x / 2) :=
      mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)
    _ ≤ (4 * ((16 / c) ^ 2 * Real.exp (c / 8 * x))) * Real.exp (K - c * x / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by norm_num)) (Real.exp_nonneg _)
    _ = _ := by
      unfold conditioningPolynomialConstant
      calc
        _ = (4 * (16 / c) ^ 2) *
            (Real.exp (c / 8 * x) * Real.exp (K - c * x / 2)) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          ring

theorem conditioningFineRadiusSq_ge_one {C D p a : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1) :
    1 ≤ conditioningFineRadiusSq C D p a := by
  have hl := log_inverse_precision_nonneg ha haone
  unfold conditioningFineRadiusSq
  nlinarith

/-- Polynomial constants are absorbed by the D>=1 term, before dividing by sqrt(a). -/
theorem conditioningFineRadiusSq_polynomial_tail_div_sqrt_le
    {c C C₀ rate D p a K : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hK : K ≤ C₀ * D)
    (hDcoef : C₀ + max 0 (Real.log (conditioningPolynomialConstant c)) ≤ 3 * c * C / 8)
    (hpcoef : rate ≤ 3 * c * C / 8) (hlogcoef : 1 / 2 ≤ 3 * c * C / 8) :
    (1 + conditioningFineRadiusSq C D p a) ^ 2 *
      Real.exp (K - c * conditioningFineRadiusSq C D p a / 2) / Real.sqrt a ≤
        Real.exp (-rate * p) := by
  have hP := conditioningPolynomialConstant_pos hc
  have hpoly := conditioning_polynomial_slack hc (conditioningFineRadiusSq_ge_one hC hD hp ha haone) (K := K)
  have hlogP : Real.log (conditioningPolynomialConstant c) ≤
      max 0 (Real.log (conditioningPolynomialConstant c)) * D := by
    have hm := mul_nonneg (le_max_left 0 (Real.log (conditioningPolynomialConstant c)))
      (show 0 ≤ D - 1 by linarith)
    nlinarith [le_max_right 0 (Real.log (conditioningPolynomialConstant c))]
  have hbudget := conditioningFineRadiusSq_tail_budget (c := 3 * c / 4) (C := C) (rate := rate)
    (C₀ := C₀ + max 0 (Real.log (conditioningPolynomialConstant c)))
    (by linarith : 0 ≤ D) hp ha haone (by nlinarith) (by nlinarith) (by nlinarith)
  have habsorb : Real.exp (K + Real.log (conditioningPolynomialConstant c) -
      3 * c * conditioningFineRadiusSq C D p a / 8) / Real.sqrt a ≤ Real.exp (-rate * p) :=
    exponential_tail_div_sqrt_le ha (by nlinarith)
  calc
    _ ≤ (conditioningPolynomialConstant c *
        Real.exp (K - 3 * c * conditioningFineRadiusSq C D p a / 8)) / Real.sqrt a :=
      div_le_div_of_nonneg_right hpoly (Real.sqrt_nonneg a)
    _ = Real.exp (K + Real.log (conditioningPolynomialConstant c) -
        3 * c * conditioningFineRadiusSq C D p a / 8) / Real.sqrt a := by
      congr 1
      calc
        _ = Real.exp (Real.log (conditioningPolynomialConstant c)) *
            Real.exp (K - 3 * c * conditioningFineRadiusSq C D p a / 8) := by rw [Real.exp_log hP]
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ _ := habsorb

/-- A fixed extra positive prefactor costs only its positive logarithm in the radius coefficient. -/
theorem conditioningFineRadiusSq_prefactor_polynomial_tail_div_sqrt_le
    {c C C₀ rate D p a K P : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hK : K ≤ C₀ * D)
    (hDcoef : C₀ + max 0 (Real.log P) + max 0 (Real.log (conditioningPolynomialConstant c)) ≤
      3 * c * C / 8)
    (hpcoef : rate ≤ 3 * c * C / 8) (hlogcoef : 1 / 2 ≤ 3 * c * C / 8) :
    P * (1 + conditioningFineRadiusSq C D p a) ^ 2 *
      Real.exp (K - c * conditioningFineRadiusSq C D p a / 2) / Real.sqrt a ≤
        Real.exp (-rate * p) := by
  have hlogP : Real.log P ≤ max 0 (Real.log P) * D := by
    have hm := mul_nonneg (le_max_left 0 (Real.log P)) (show 0 ≤ D - 1 by linarith)
    nlinarith [le_max_right 0 (Real.log P)]
  have h := conditioningFineRadiusSq_polynomial_tail_div_sqrt_le
    (K := K + Real.log P) (C₀ := C₀ + max 0 (Real.log P)) hc hC hD hp ha haone
    (by nlinarith) hDcoef hpcoef hlogcoef
  have he : Real.exp (K + Real.log P - c * conditioningFineRadiusSq C D p a / 2) =
      P * Real.exp (K - c * conditioningFineRadiusSq C D p a / 2) := by
    calc
      _ = Real.exp (Real.log P) * Real.exp (K - c * conditioningFineRadiusSq C D p a / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [Real.exp_log hP]
  rw [he] at h
  convert h using 1
  ring

end SqrtDiffusion.Posterior
