import SqrtDiffusion.Channel.GaussianCell
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
omit [Fintype ι] in
lemma mass_smul_cond_eq_restrict (μ : Measure E) [IsFiniteMeasure μ]
    (A : Set E) (hA : μ A ≠ 0) : (μ A) • cond μ A = μ.restrict A := by
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hA (measure_ne_top μ A), one_smul]
lemma cond_ae_ball (μ : Measure E) [IsFiniteMeasure μ] (A : Set E)
    (hA : MeasurableSet A) (c : E) (r : ℝ) (hball : ∀ x ∈ A, ‖x-c‖ ≤ r) :
    ∀ᵐ x ∂cond μ A, ‖x-c‖ ≤ r := by
  apply Measure.ae_smul_measure
  exact (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall hball)
lemma quadraticNormalizer_cond_lower (μ : Measure E) [IsProbabilityMeasure μ]
    (A : Set E) (hA : MeasurableSet A) (hp : μ A ≠ 0) (c z : E) {r : ℝ}
    (hr : 0 ≤ r) (hball : ∀ x ∈ A, ‖x-c‖ ≤ r) :
    μ.real A * Real.exp (-(‖z-∫ x, x ∂cond μ A‖^2+r^2)/2) ≤ quadraticNormalizer μ 1 z := by
  let := cond_isProbabilityMeasure hp
  have hb := cond_ae_ball μ A hA c r hball
  have hl := memLp_of_ae_ball (cond μ A) c r hb 2
  have hj := gaussian_convolution_jensen (cond μ A) hl z
  have hv := integral_centered_sq_le_ball (cond μ A) c hr hb
  have he : Real.exp (-(‖z-∫ x, x ∂cond μ A‖^2+r^2)/2) ≤
      ∫ x, quadraticWeight 1 z x ∂cond μ A := by
    have hj' : Real.exp (-(‖z-∫ x, x ∂cond μ A‖^2 + ∫ x, ‖x-∫ y, y ∂cond μ A‖^2 ∂cond μ A)/2) ≤ ∫ x, quadraticWeight 1 z x ∂cond μ A := by
      simpa only [quadraticWeight, one_smul] using hj
    refine (Real.exp_le_exp.mpr ?_).trans hj'
    linarith
  have hm := integral_mono_measure (μ.restrict_le_self (s := A))
    (Filter.Eventually.of_forall (fun x => (quadraticWeight_pos 1 z x).le))
    (integrable_quadraticWeight μ 1 z)
  rw [← mass_smul_cond_eq_restrict μ A hp, integral_smul_measure] at hm
  change (μ A).toReal * (∫ x, quadraticWeight 1 z x ∂cond μ A) ≤ _ at hm
  exact (mul_le_mul_of_nonneg_left he (measureReal_nonneg)).trans hm
lemma sqrt_mass_exp_lower_of_two_bounds {p q Q a b : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : 0 ≤ Q)
    (ha : p*Real.exp a ≤ Q) (hb : q*Real.exp b ≤ Q) :
    Real.sqrt p * Real.sqrt q * Real.exp ((a+b)/2) ≤ Q := by
  have hm := mul_le_mul ha hb (mul_nonneg hq (Real.exp_pos _).le) hQ
  have he : (Real.sqrt p * Real.sqrt q * Real.exp ((a+b)/2))^2 =
      (p*Real.exp a)*(q*Real.exp b) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq,
      ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*((a+b)/2)=a+b by ring, Real.exp_add]
    ring
  nlinarith [sq_nonneg (Q + Real.sqrt p * Real.sqrt q * Real.exp ((a+b)/2))]
end SqrtDiffusion.Channel
