import SqrtDiffusion.Probability.RareMixture

/-!
# Extended Jensen--Shannon decomposition

The Bayes identity holds for every probability output law, including singular
laws and infinite KL. Finite mixture-to-output KL is equivalent to finiteness
of both component divergences; no finiteness premise is imposed publicly.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity

variable {X : Type*} [MeasurableSpace X]

/-- The literal equal-weight mixture of two laws. -/
def halfMixture (P R : Measure X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • P + (2 : ℝ≥0∞)⁻¹ • R

theorem halfMixture_comm (P R : Measure X) : halfMixture P R = halfMixture R P :=
  add_comm _ _

instance halfMixture_isProbabilityMeasure (P R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (halfMixture P R) := by
  constructor
  simp only [halfMixture, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

theorem absolutelyContinuous_halfMixture_left (P R : Measure X) :
    P ≪ halfMixture P R :=
  (Measure.absolutelyContinuous_smul (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)).add_right _

theorem absolutelyContinuous_halfMixture_right (P R : Measure X) :
    R ≪ halfMixture P R := by
  rw [halfMixture_comm]
  exact absolutelyContinuous_halfMixture_left R P

theorem integrable_halfMixture_iff (P R : Measure X) (f : X → ℝ) :
    Integrable f (halfMixture P R) ↔ Integrable f P ∧ Integrable f R := by
  simp only [halfMixture, integrable_add_measure,
    integrable_smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0) (by norm_num)]

theorem integral_halfMixture (P R : Measure X) (f : X → ℝ)
    (hP : Integrable f P) (hR : Integrable f R) :
    (∫ x, f x ∂halfMixture P R) =
      (2 : ℝ)⁻¹ * (∫ x, f x ∂P) + (2 : ℝ)⁻¹ * (∫ x, f x ∂R) := by
  rw [halfMixture, integral_add_measure (hP.smul_measure (by norm_num))
    (hR.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure]
  simp

variable (P R Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    [IsProbabilityMeasure Q]

/-- Each component has a genuine integrable likelihood ratio to the mixture. -/
theorem integrable_llr_halfMixture_left : Integrable (llr P (halfMixture P R)) P := by
  have h := SqrtDiffusion.Probability.integrable_llr_probabilityMixture P R P
    (1/2) (by norm_num) (by norm_num) Measure.AbsolutelyContinuous.rfl
    ((integrable_congr (llr_self P)).2 (integrable_zero _ _ _))
  have he : SqrtDiffusion.probabilityMixture R P (1/2) = halfMixture P R := by
    have hc : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    norm_num [SqrtDiffusion.probabilityMixture, halfMixture, add_comm, hc]
  rwa [he] at h

theorem integrable_llr_halfMixture_right : Integrable (llr R (halfMixture P R)) R := by
  rw [halfMixture_comm]
  exact integrable_llr_halfMixture_left R P

/-- Both terms in Jensen--Shannon divergence are finite, without any relation
between the component laws. -/
theorem klDiv_halfMixture_left_ne_top : klDiv P (halfMixture P R) ≠ ∞ :=
  klDiv_ne_top (absolutelyContinuous_halfMixture_left P R)
    (integrable_llr_halfMixture_left P R)

theorem klDiv_halfMixture_right_ne_top : klDiv R (halfMixture P R) ≠ ∞ :=
  klDiv_ne_top (absolutelyContinuous_halfMixture_right P R)
    (integrable_llr_halfMixture_right P R)

/-- The RN chain rule, with the almost-everywhere statement under its first law. -/
private theorem llr_cocycle (A B C : Measure X)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C]
    (hAB : A ≪ B) (hBC : B ≪ C) :
    llr A C =ᵐ[A] fun x => llr A B x + llr B C x := by
  filter_upwards [hAB.ae_eq (Measure.rnDeriv_mul_rnDeriv' (μ := A) (ν := B) (κ := C) hBC),
    Measure.rnDeriv_pos hAB, hAB.ae_le (Measure.rnDeriv_lt_top A B),
    hAB.ae_le (Measure.rnDeriv_pos hBC),
    (hAB.trans hBC).ae_le (Measure.rnDeriv_lt_top B C)] with x hx hpos htop hbpos hbtop
  change A.rnDeriv B x * B.rnDeriv C x = A.rnDeriv C x at hx
  rw [llr, ← hx, ENNReal.toReal_mul, Real.log_mul
    (ENNReal.toReal_pos hpos.ne' htop.ne).ne'
    (ENNReal.toReal_pos hbpos.ne' hbtop.ne).ne']
  rfl

private theorem integrable_llr_halfMixture_cocycle_iff
    (hMQ : halfMixture P R ≪ Q) :
    Integrable (llr P Q) P ↔ Integrable (llr (halfMixture P R) Q) P := by
  rw [integrable_congr (llr_cocycle P (halfMixture P R) Q
    (absolutelyContinuous_halfMixture_left P R) hMQ),
    integrable_add_iff_integrable_right' (integrable_llr_halfMixture_left P R)]

/-- The mixture has finite KL to an arbitrary output exactly when both
components do. This includes singularity as well as nonintegrable log ratios. -/
theorem klDiv_halfMixture_ne_top_iff :
    klDiv (halfMixture P R) Q ≠ ∞ ↔ klDiv P Q ≠ ∞ ∧ klDiv R Q ≠ ∞ := by
  by_cases hMQ : halfMixture P R ≪ Q
  · have hPQ := (absolutelyContinuous_halfMixture_left P R).trans hMQ
    have hRQ := (absolutelyContinuous_halfMixture_right P R).trans hMQ
    simp only [klDiv_ne_top_iff, hMQ, hPQ, hRQ, true_and]
    rw [integrable_halfMixture_iff,
      ← integrable_llr_halfMixture_cocycle_iff P R Q hMQ]
    have hr := integrable_llr_halfMixture_cocycle_iff R P Q
      (by rwa [halfMixture_comm])
    rw [halfMixture_comm R P] at hr
    exact and_congr Iff.rfl hr.symm
  · constructor
    · intro h
      exact False.elim (hMQ (klDiv_ne_top_iff.mp h).1)
    · rintro ⟨hp, hr⟩
      exact False.elim (hMQ (Measure.AbsolutelyContinuous.add_left
        ((klDiv_ne_top_iff.mp hp).1.smul_left (2 : ℝ≥0∞)⁻¹)
        ((klDiv_ne_top_iff.mp hr).1.smul_left (2 : ℝ≥0∞)⁻¹)))

/-- Actual Jensen--Shannon divergence, as an extended nonnegative quantity. -/
def jensenShannon (P R : Measure X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * klDiv P (halfMixture P R) +
    (2 : ℝ≥0∞)⁻¹ * klDiv R (halfMixture P R)

theorem jensenShannon_ne_top : jensenShannon P R ≠ ∞ := by
  unfold jensenShannon
  have hp := klDiv_halfMixture_left_ne_top P R
  have hr := klDiv_halfMixture_right_ne_top P R
  finiteness

/-- Exact Bayes/Jensen--Shannon identity for every probability output law.
There are no absolute continuity, finite-KL or moment hypotheses. -/
theorem weighted_klDiv_bayes_identity :
    (2 : ℝ≥0∞)⁻¹ * klDiv P Q + (2 : ℝ≥0∞)⁻¹ * klDiv R Q =
      jensenShannon P R + klDiv (halfMixture P R) Q := by
  by_cases hM : klDiv (halfMixture P R) Q = ∞
  · by_cases hp : klDiv P Q = ∞
    · simp [hp, hM]
    have hr : klDiv R Q = ∞ := by
      by_contra hr
      exact ((klDiv_halfMixture_ne_top_iff P R Q).2 ⟨hp, hr⟩) hM
    simp [hr, hM]
  · obtain ⟨hp, hr⟩ := (klDiv_halfMixture_ne_top_iff P R Q).1 hM
    obtain ⟨hMQ, hiM⟩ := klDiv_ne_top_iff.mp hM
    obtain ⟨hPQ, hiP⟩ := klDiv_ne_top_iff.mp hp
    obtain ⟨hRQ, hiR⟩ := klDiv_ne_top_iff.mp hr
    have hPM := absolutelyContinuous_halfMixture_left P R
    have hRM := absolutelyContinuous_halfMixture_right P R
    have hiPM := integrable_llr_halfMixture_left P R
    have hiRM := integrable_llr_halfMixture_right P R
    have ⟨hiMP, hiMR⟩ := (integrable_halfMixture_iff P R _).1 hiM
    have hPint : (∫ x, llr P Q x ∂P) =
        (∫ x, llr P (halfMixture P R) x ∂P) +
          (∫ x, llr (halfMixture P R) Q x ∂P) := by
      rw [integral_congr_ae (llr_cocycle P _ Q hPM hMQ), integral_add hiPM hiMP]
    have hRint : (∫ x, llr R Q x ∂R) =
        (∫ x, llr R (halfMixture P R) x ∂R) +
          (∫ x, llr (halfMixture P R) Q x ∂R) := by
      rw [integral_congr_ae (llr_cocycle R _ Q hRM hMQ), integral_add hiRM hiMR]
    have hpM := klDiv_halfMixture_left_ne_top P R
    have hrM := klDiv_halfMixture_right_ne_top P R
    have hj := jensenShannon_ne_top P R
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add hj hM]
    unfold jensenShannon
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [toReal_klDiv hPQ hiP, toReal_klDiv hRQ hiR,
      toReal_klDiv hPM hiPM, toReal_klDiv hRM hiRM, toReal_klDiv hMQ hiM]
    simp only [probReal_univ, add_sub_cancel_right]
    rw [hPint, hRint, integral_halfMixture P R _ hiMP hiMR]
    ring

/-- The Jensen--Shannon Bayes risk lower-bounds the worst target-first KL
risk of every common output law. -/
theorem jensenShannon_le_max_klDiv :
    jensenShannon P R ≤ max (klDiv P Q) (klDiv R Q) := by
  calc
    _ ≤ jensenShannon P R + klDiv (halfMixture P R) Q := le_self_add
    _ = (2 : ℝ≥0∞)⁻¹ * klDiv P Q + (2 : ℝ≥0∞)⁻¹ * klDiv R Q :=
      (weighted_klDiv_bayes_identity P R Q).symm
    _ ≤ (2 : ℝ≥0∞)⁻¹ * max (klDiv P Q) (klDiv R Q) +
        (2 : ℝ≥0∞)⁻¹ * max (klDiv P Q) (klDiv R Q) :=
      add_le_add (mul_le_mul (le_refl _) (le_max_left _ _) zero_le zero_le)
        (mul_le_mul (le_refl _) (le_max_right _ _) zero_le zero_le)
    _ = _ := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end DiffusionLower.Ambiguity
