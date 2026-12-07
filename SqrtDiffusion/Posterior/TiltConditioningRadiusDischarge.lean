import SqrtDiffusion.Posterior.TiltConditioningRawEnvelope

/-! Fixed choices and actual-radius discharge for fine/coarse conditioning consumers. -/
noncomputable section
namespace SqrtDiffusion.Posterior

/-- Fixed radius coefficient, chosen before D,p,a,K or the anchor. -/
def conditioningRadiusCoefficient (c C₀ rate : ℝ) : ℝ :=
  max 1 (max C₀ ((8 / (3 * c)) *
    max (C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
      max 0 (Real.log (conditioningPolynomialConstant c))) (max rate (1 / 2))))

/-- The actual nonnegative conditioning radius, including the logarithmic fine-precision term. -/
def conditioningChosenRadius (c C₀ rate D p a : ℝ) : ℝ :=
  Real.sqrt (conditioningFineRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p a)

/-- All coefficient budgets depend only on fixed constants. -/
theorem conditioningRadiusCoefficient_control {c C₀ rate : ℝ} (hc : 0 < c) :
    1 ≤ conditioningRadiusCoefficient c C₀ rate ∧
    C₀ ≤ conditioningRadiusCoefficient c C₀ rate ∧
    C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
      max 0 (Real.log (conditioningPolynomialConstant c)) ≤
      3 * c * conditioningRadiusCoefficient c C₀ rate / 8 ∧
    rate ≤ 3 * c * conditioningRadiusCoefficient c C₀ rate / 8 ∧
    1 / 2 ≤ 3 * c * conditioningRadiusCoefficient c C₀ rate / 8 := by
  let A := max (C₀ + max 0 (Real.log (conditioningRawEnvelopeConstant c)) +
    max 0 (Real.log (conditioningPolynomialConstant c))) (max rate (1 / 2))
  have hscale : (8 / (3 * c)) * A ≤ conditioningRadiusCoefficient c C₀ rate :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hscale' : 8 * A / (3 * c) ≤ conditioningRadiusCoefficient c C₀ rate := by
    convert hscale using 1
    ring
  have h := (div_le_iff₀ (show 0 < 3 * c by positivity)).mp hscale'
  have hA : A ≤ 3 * c * conditioningRadiusCoefficient c C₀ rate / 8 := by nlinarith
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans hA
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans hA)

/-- The explicit positive precision threshold is fixed after the radius coefficient. -/
theorem conditioningChosenPrecisionThreshold_pos {c C₀ rate : ℝ} (hc : 0 < c) :
    0 < conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate) :=
  conditioningPrecisionThreshold_pos hc (conditioningRadiusCoefficient_control hc).1

/-- Natural fine precision supplies every radius, order and precision inequality used by the scalar envelope. -/
theorem conditioningChosenRadius_numerical_control {c C₀ rate D p a K : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a)
    (_hK : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate)) :
    let R := conditioningChosenRadius c C₀ rate D p a
    a ≤ 1 ∧ 1 ≤ R ∧ K ≤ R ^ 2 ∧ p ≤ R ^ 2 ∧
      a * p ^ 2 ≤ c / 32 ∧ a * p * R ^ 2 ≤ 1 / 32 ∧
      R ^ 2 = conditioningFineRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p a := by
  let C := conditioningRadiusCoefficient c C₀ rate
  obtain ⟨hC, hC₀, _, _, _⟩ := conditioningRadiusCoefficient_control (C₀ := C₀) (rate := rate) hc
  obtain ⟨haone, hap2, hrad⟩ := conditioningPrecisionThreshold_discharge hc hC hD hp ha hprec
  have hx := conditioningFineRadiusSq_ge_one hC hD (show 0 ≤ p by linarith) ha haone
  have hx₀ : 0 ≤ conditioningFineRadiusSq C D p a := by linarith
  have hsq : (conditioningChosenRadius c C₀ rate D p a) ^ 2 = conditioningFineRadiusSq C D p a :=
    Real.sq_sqrt hx₀
  have hR : 1 ≤ conditioningChosenRadius c C₀ rate D p a := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hx₀).2
    simpa only [one_pow] using hx
  have hlog := log_inverse_precision_nonneg ha haone
  have hbase : p ≤ D + p + Real.log (1 / a) := by linarith
  have hCp : p ≤ conditioningFineRadiusSq C D p a := by
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ D + p + Real.log (1 / a) by linarith)
    unfold conditioningFineRadiusSq
    nlinarith
  have hCK : K ≤ conditioningFineRadiusSq C D p a := by
    have hCD := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ D by linarith)
    have htail := mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ p + Real.log (1 / a) by linarith)
    unfold conditioningFineRadiusSq
    nlinarith
  refine ⟨haone, hR, ?_, ?_, hap2, ?_, hsq⟩ <;> rw [hsq]
  · exact hCK
  · exact hCp
  · exact hrad

/-- The chosen radius absorbs the complete common polynomial envelope, including division by sqrt(a). -/
theorem conditioningChosenRadius_envelope_div_sqrt_le {c C₀ rate D p a K : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hKD : K ≤ C₀ * D) :
    let R := conditioningChosenRadius c C₀ rate D p a
    conditioningRawEnvelopeConstant c * (1 + R ^ 2) ^ 2 * conditioningTailFactor c K R / Real.sqrt a ≤
      Real.exp (-rate * p) := by
  obtain ⟨hC, _, hcoef, hpcoef, hlcoef⟩ := conditioningRadiusCoefficient_control (C₀ := C₀) (rate := rate) hc
  have hs : (conditioningChosenRadius c C₀ rate D p a) ^ 2 =
      conditioningFineRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p a :=
    Real.sq_sqrt (conditioningFineRadiusSq_nonneg (by linarith) (by linarith) hp ha haone)
  dsimp only
  unfold conditioningTailFactor
  rw [hs]
  exact conditioningFineRadiusSq_prefactor_polynomial_tail_div_sqrt_le hc
    (conditioningRawEnvelopeConstant_pos hc) hC hD hp ha haone hKD hcoef hpcoef hlcoef

/-- A coarse precision floor bounds the actual fine radius by the source coarse scale. -/
theorem conditioningFineRadiusSq_le_coarse_scale {C D p a B : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (_hp : 0 ≤ p) (hB : 0 ≤ B)
    (hlower : Real.exp (-B * p) ≤ a) :
    conditioningFineRadiusSq C D p a ≤ C * (1 + B) * (D + p) := by
  have hl := log_inverse_precision_le_of_exp_lower hlower
  have hBD := mul_nonneg hB hD
  have hsum : D + p + Real.log (1 / a) ≤ (1 + B) * (D + p) := by nlinarith
  have h := mul_le_mul_of_nonneg_left hsum hC
  unfold conditioningFineRadiusSq
  nlinarith

/-- The common scalar coefficient also dominates the cutoff and covariance-error coefficients. -/
theorem conditioningRawEnvelopeConstant_lower_bounds {c : ℝ} (hc : 0 < c) :
    30 ≤ conditioningRawEnvelopeConstant c ∧ 14 / c ≤ conditioningRawEnvelopeConstant c := by
  let Q := Real.sqrt (2 / c) + 100 / c + 10 / Real.sqrt c + 30
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have he : 1 ≤ Real.exp (2 / c) := Real.one_le_exp_iff.mpr (by positivity)
  have h := mul_le_mul_of_nonneg_right he hQ
  have hq30 : 30 ≤ Q := by
    dsimp [Q]
    have h1 : 0 ≤ 100 / c := by positivity
    have h2 : 0 ≤ 10 / Real.sqrt c := by positivity
    linarith [Real.sqrt_nonneg (2 / c)]
  have hq14 : 14 / c ≤ Q := by
    have hx := div_le_div_of_nonneg_right (by norm_num : (14 : ℝ) ≤ 100) hc.le
    dsimp [Q]
    have hs := Real.sqrt_nonneg (2 / c)
    have hh : 0 ≤ 10 / Real.sqrt c := by positivity
    linarith
  unfold conditioningRawEnvelopeConstant
  change 30 ≤ Real.exp (2 / c) * Q ∧ 14 / c ≤ Real.exp (2 / c) * Q
  exact ⟨hq30.trans (by simpa using h), hq14.trans (by simpa using h)⟩

/-- The same fixed fine-radius budget is at most one even before division. -/
theorem conditioningChosenRadius_envelope_le_one {c C₀ rate D p a K : ℝ}
    (hc : 0 < c) (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hp : 0 ≤ p)
    (ha : 0 < a) (haone : a ≤ 1) (hKD : K ≤ C₀ * D) :
    let R := conditioningChosenRadius c C₀ rate D p a
    conditioningRawEnvelopeConstant c * (1 + R ^ 2) ^ 2 * conditioningTailFactor c K R ≤ 1 := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsone : Real.sqrt a ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by simpa using haone)
  have he : Real.exp (-rate * p) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := (div_le_iff₀ hs).mp (conditioningChosenRadius_envelope_div_sqrt_le (rate := rate) hc hD hp ha haone hKD)
  have hx := mul_le_mul he hsone hs.le (by norm_num : (0 : ℝ) ≤ 1)
  exact h.trans (by simpa using hx)

/-- The actual chosen radius discharges positive-good-mass and conditional covariance-error cutoffs. -/
theorem conditioningChosenRadius_cutoffs {c C₀ rate D p a K : ℝ}
    (hc : 0 < c) (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a)
    (hK : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate)) :
    let R := conditioningChosenRadius c C₀ rate D p a
    conditioningTailFactor c K R ≤ 1 / 2 ∧ conditioningCovarianceError c K R ≤ 1 := by
  let R := conditioningChosenRadius c C₀ rate D p a
  obtain ⟨haone, hR, hKR, _, _, _, _⟩ := conditioningChosenRadius_numerical_control hc hD hp ha hK hKD hprec
  have hen := conditioningChosenRadius_envelope_le_one hc hrate hD (show 0 ≤ p by linarith) ha haone hKD
  obtain ⟨hM30, hM14⟩ := conditioningRawEnvelopeConstant_lower_bounds hc
  let E := conditioningTailFactor c K R
  let M := conditioningRawEnvelopeConstant c
  let S := (1 + R ^ 2) ^ 2
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hM : 0 ≤ M := (conditioningRawEnvelopeConstant_pos hc).le
  have hS : 1 ≤ S := by dsimp [S]; nlinarith [sq_nonneg (R ^ 2)]
  have hRS : R ^ 2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg (R ^ 2)]
  have hME : M * E ≤ M * S * E := by
    have h := mul_le_mul_of_nonneg_left hS hM
    have hh := mul_le_mul_of_nonneg_right h hE
    nlinarith
  have h30E := mul_le_mul_of_nonneg_right hM30 hE
  have hhalf : E ≤ 1 / 2 := by
    change M * S * E ≤ 1 at hen
    change 30 * E ≤ M * E at h30E
    nlinarith only [hen, hME, h30E]
  have hη : conditioningCovarianceError c K R ≤ M * S * E := by
    have hKS := hKR.trans hRS
    have h1 := mul_le_mul_of_nonneg_left hKS (show 0 ≤ 14 / c by positivity)
    have h2 := mul_le_mul_of_nonneg_right hM14 (show 0 ≤ S by positivity)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hE
    unfold conditioningCovarianceError
    convert h3 using 1
    ring
  exact ⟨hhalf, hη.trans hen⟩

/-- Every actual scalar raw-error ledger is exponentially small after division,
from the fixed radius and one natural precision condition. -/
theorem conditioningChosenRadius_raw_error_div_sqrt_le {c C₀ rate D p a K b : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a)
    (hK : 1 ≤ K) (hKD : K ≤ C₀ * D) (hb : 0 ≤ b)
    (hbR : b ≤ (conditioningChosenRadius c C₀ rate D p a) ^ 2)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate)) :
    let R := conditioningChosenRadius c C₀ rate D p a
    conditioningRawErrorSum c K R a p b / Real.sqrt a ≤ Real.exp (-rate * p) := by
  obtain ⟨haone, hR, hKR, hpR, _, hrad, _⟩ := conditioningChosenRadius_numerical_control hc hD hp ha hK hKD hprec
  have h := div_le_div_of_nonneg_right
    (conditioningRawErrorSum_le hc hK hKR hR hp hpR ha haone hb hbR hrad) (Real.sqrt_nonneg a)
  exact h.trans (conditioningChosenRadius_envelope_div_sqrt_le hc hD (by linarith) ha haone hKD)

/-- The natural full-radius anchor scale sqrt(D) is eligible for the chosen fine radius. -/
theorem conditioningChosenRadius_sq_ge_dimension {c C₀ rate D p a : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1) :
    D ≤ (conditioningChosenRadius c C₀ rate D p a) ^ 2 := by
  have hC := (conditioningRadiusCoefficient_control (C₀ := C₀) (rate := rate) hc).1
  have hlog := log_inverse_precision_nonneg ha haone
  have hs : (conditioningChosenRadius c C₀ rate D p a) ^ 2 =
      conditioningFineRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p a :=
    Real.sq_sqrt (conditioningFineRadiusSq_nonneg (by linarith) hD hp ha haone)
  rw [hs]
  have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ D + p + Real.log (1 / a) by positivity)
  unfold conditioningFineRadiusSq
  nlinarith

/-- Nonempty fixed choices precede all data and discharge every numerical cutoff
and the full scalar divided-error sum from one natural precision hypothesis. -/
theorem conditioningRadiusChoices_exist {c C₀ rate : ℝ} (hc : 0 < c) (hrate : 0 ≤ rate) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ D p a K : ℝ,
      1 ≤ D → 2 ≤ p → 0 < a → 1 ≤ K → K ≤ C₀ * D → a * p ^ 2 * D ≤ ε →
      let R := Real.sqrt (conditioningFineRadiusSq C D p a)
      a ≤ 1 ∧ 1 ≤ R ∧ K ≤ R ^ 2 ∧ p ≤ R ^ 2 ∧ D ≤ R ^ 2 ∧
        a * p ^ 2 ≤ c / 32 ∧ a * p * R ^ 2 ≤ 1 / 32 ∧
        conditioningTailFactor c K R ≤ 1 / 2 ∧ conditioningCovarianceError c K R ≤ 1 ∧
        ∀ b : ℝ, 0 ≤ b → b ≤ R ^ 2 →
          conditioningRawErrorSum c K R a p b / Real.sqrt a ≤ Real.exp (-rate * p) := by
  refine ⟨conditioningRadiusCoefficient c C₀ rate,
    conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate),
    (conditioningRadiusCoefficient_control hc).1, conditioningChosenPrecisionThreshold_pos hc, ?_⟩
  intro D p a K hD hp ha hK hKD hprec
  obtain ⟨haone, hR, hKR, hpR, hap2, hrad, _⟩ :=
    conditioningChosenRadius_numerical_control hc hD hp ha hK hKD hprec
  obtain ⟨hcut, hη⟩ := conditioningChosenRadius_cutoffs hc hrate hD hp ha hK hKD hprec
  refine ⟨haone, hR, hKR, hpR,
    conditioningChosenRadius_sq_ge_dimension hc (by linarith) (by linarith) ha haone,
    hap2, hrad, hcut, hη, ?_⟩
  intro b hb hbR
  exact conditioningChosenRadius_raw_error_div_sqrt_le hc hD hp ha hK hKD hb hbR hprec

end SqrtDiffusion.Posterior
