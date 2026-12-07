import SqrtDiffusion.Tests.GaussianQuadraticArrayMGF

/-! # Sharp actual PSD Gaussian probe-array concentration -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianArrayFrobenius (B : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq B / N)

def gaussianArrayOperator (B : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  ‖Posterior.gaussianMatrixLinearMap B‖ / N

omit [DecidableEq ι] in
private theorem array_frobenius_sq (B : Matrix ι ι ℝ) (N : ℕ) :
    gaussianArrayFrobenius B N ^ 2 = Posterior.frobeniusSq B / N := by
  apply Real.sq_sqrt
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (Nat.cast_nonneg _)

private theorem array_zero_of_frobenius_zero (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (N : ℕ) (hN : 0 < N) (hF : gaussianArrayFrobenius B N = 0) :
    gaussianArrayCenteredQuadratic B N = fun _ => 0 := by
  have hfrob : Posterior.frobeniusSq B = 0 := by
    have hs := array_frobenius_sq B N
    rw [hF, zero_pow (by decide)] at hs
    exact (div_eq_zero_iff).mp hs.symm |>.resolve_right (Nat.cast_ne_zero.mpr hN.ne')
  have hdiag : diagonalFrobenius hB.eigenvalues = 0 := by
    unfold diagonalFrobenius
    rw [← frobeniusSq_eq_sum_eigenvalues_sq B hB, hfrob, Real.sqrt_zero]
  funext g
  unfold gaussianArrayCenteredQuadratic
  simp_rw [gaussian_quadratic_eq_diagonal B hB,
    diagonalCenteredQuadratic_zero_of_frobenius_zero hB.eigenvalues hdiag]
  simp

/-- Exact lower tail on the actual independent PSD matrix probe array. -/
theorem gaussian_psd_array_lower_tail (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) {g | gaussianArrayCenteredQuadratic B N g <
      -2 * gaussianArrayFrobenius B N * Real.sqrt t} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases ht0 : t = 0
  · subst t
    simpa only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] using
      prob_le_one (μ := Measure.pi (fun _ : Fin N => stdGaussian E))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hF0 : gaussianArrayFrobenius B N = 0
  · rw [array_zero_of_frobenius_zero B hB.isHermitian N hN hF0, hF0]
    simp
  have hF : 0 < gaussianArrayFrobenius B N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hF0)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let θ := Real.sqrt t / gaussianArrayFrobenius B N
  have hθ : 0 < θ := div_pos (Real.sqrt_pos.mpr htpos) hF
  have hcoeff (i : ι) : (-θ / N) * hB.isHermitian.eigenvalues i < 1 / 2 := by
    have h := mul_nonneg (div_nonneg hθ.le hn.le) (hB.eigenvalues_nonneg i)
    rw [neg_div, neg_mul]
    linarith
  have hi := integrable_exp_gaussianArrayCenteredQuadratic B hB.isHermitian N (-θ) hcoeff
  have hm := integral_exp_neg_gaussianArrayCenteredQuadratic_upper B hB N hN θ hθ.le
  have h := exponential_markov_real (Measure.pi (fun _ : Fin N => stdGaussian E))
    (fun g => -gaussianArrayCenteredQuadratic B N g) (measurable_gaussianArrayCenteredQuadratic B N |>.neg)
    θ (2 * gaussianArrayFrobenius B N * Real.sqrt t) (θ ^ 2 * (Posterior.frobeniusSq B / N)) hθ
    (by simpa only [neg_mul, mul_neg] using hi) (by simpa only [neg_mul, mul_neg] using hm)
  have hexp : θ ^ 2 * (Posterior.frobeniusSq B / N) -
      θ * (2 * gaussianArrayFrobenius B N * Real.sqrt t) = -t := by
    rw [← array_frobenius_sq B N]
    dsimp [θ]
    field_simp [hF.ne']
    nlinarith [Real.sq_sqrt ht]
  rw [hexp] at h
  have he : {g | gaussianArrayCenteredQuadratic B N g < -2 * gaussianArrayFrobenius B N * Real.sqrt t} =
      {g | 2 * gaussianArrayFrobenius B N * Real.sqrt t < -gaussianArrayCenteredQuadratic B N g} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hh <;> linarith
  rwa [← he] at h

/-- Exact upper tail, with operator coefficient two, including zero covariance. -/
theorem gaussian_psd_array_upper_tail (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) {g |
      2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t <
      gaussianArrayCenteredQuadratic B N g} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hM0 : 0 ≤ gaussianArrayOperator B N := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  by_cases ht0 : t = 0
  · subst t
    simpa only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] using
      prob_le_one (μ := Measure.pi (fun _ : Fin N => stdGaussian E))
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hF0 : gaussianArrayFrobenius B N = 0
  · rw [array_zero_of_frobenius_zero B hB.isHermitian N hN hF0, hF0]
    have hMt : 0 ≤ 2 * gaussianArrayOperator B N * t := by positivity
    simp [not_lt_of_ge hMt]
  have hF : 0 < gaussianArrayFrobenius B N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hF0)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let θ := Real.sqrt t / (gaussianArrayFrobenius B N + 2 * gaussianArrayOperator B N * Real.sqrt t)
  have hden : 0 < gaussianArrayFrobenius B N + 2 * gaussianArrayOperator B N * Real.sqrt t := by positivity
  have hθ : 0 < θ := div_pos (Real.sqrt_pos.mpr htpos) hden
  have hsmall : 2 * θ * gaussianArrayOperator B N < 1 := by
    dsimp [θ]
    rw [show 2 * (Real.sqrt t / (gaussianArrayFrobenius B N + 2 * gaussianArrayOperator B N * Real.sqrt t)) * gaussianArrayOperator B N =
      (2 * Real.sqrt t * gaussianArrayOperator B N) / (gaussianArrayFrobenius B N + 2 * gaussianArrayOperator B N * Real.sqrt t) by ring]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hcoeff (i : ι) : (θ / N) * hB.isHermitian.eigenvalues i < 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (psd_eigenvalue_le_operatorNorm B hB i) (div_nonneg hθ.le hn.le)
    have hs : 2 * (θ / N) * ‖Posterior.gaussianMatrixLinearMap B‖ < 1 := by
      convert hsmall using 1
      unfold gaussianArrayOperator
      ring
    linarith
  have hi := integrable_exp_gaussianArrayCenteredQuadratic B hB.isHermitian N θ hcoeff
  have hm := integral_exp_gaussianArrayCenteredQuadratic_upper B hB N hN θ hθ.le hsmall
  have h := exponential_markov_real (Measure.pi (fun _ : Fin N => stdGaussian E))
    (gaussianArrayCenteredQuadratic B N) (measurable_gaussianArrayCenteredQuadratic B N)
    θ (2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t)
    (θ ^ 2 * (Posterior.frobeniusSq B / N) / (1 - 2 * θ * gaussianArrayOperator B N)) hθ hi hm
  have hexp : θ ^ 2 * (Posterior.frobeniusSq B / N) / (1 - 2 * θ * gaussianArrayOperator B N) -
      θ * (2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t) = -t := by
    rw [← array_frobenius_sq B N]
    dsimp [θ]
    have htEq := Real.sq_sqrt ht
    field_simp [hden.ne', hF.ne']
    nlinarith
  rwa [hexp] at h

/-- Both exact tails on the SAME actual independent Gaussian PSD probe array. -/
theorem gaussian_psd_array_two_sided_tail (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) {g | gaussianArrayCenteredQuadratic B N g <
      -2 * gaussianArrayFrobenius B N * Real.sqrt t ∨
      2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t <
      gaussianArrayCenteredQuadratic B N g} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  change (Measure.pi (fun _ : Fin N => stdGaussian E))
    ({g | gaussianArrayCenteredQuadratic B N g < -2 * gaussianArrayFrobenius B N * Real.sqrt t} ∪
      {g | 2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t <
        gaussianArrayCenteredQuadratic B N g}) ≤ _
  calc
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) :=
      add_le_add (gaussian_psd_array_lower_tail B hB N hN t ht)
        (gaussian_psd_array_upper_tail B hB N hN t ht)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

/-- The actual empirical uncentered matrix quadratic. -/
def gaussianArrayQuadratic (B : Matrix ι ι ℝ) (N : ℕ) (g : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, ⟪g j, Posterior.gaussianMatrixLinearMap B (g j)⟫

omit [DecidableEq ι] in
theorem gaussianArrayCenteredQuadratic_eq (B : Matrix ι ι ℝ) (N : ℕ) (hN : 0 < N) (g : Fin N → E) :
    gaussianArrayCenteredQuadratic B N g = gaussianArrayQuadratic B N g - Matrix.trace B := by
  unfold gaussianArrayCenteredQuadratic gaussianArrayQuadratic
  rw [Finset.sum_sub_distrib, mul_sub]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

omit [DecidableEq ι] in
private theorem array_frobenius_threshold (B : Matrix ι ι ℝ) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    gaussianArrayFrobenius B N * Real.sqrt t =
      Real.sqrt (Posterior.frobeniusSq B) * Real.sqrt (t / N) := by
  unfold gaussianArrayFrobenius
  have hfrob : 0 ≤ Posterior.frobeniusSq B :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [Real.sqrt_div hfrob, Real.sqrt_div ht]
  ring

/-- Source-form sharp PSD quadratic concentration for the actual independent probe array.
No MGF, spectral representation or concentration hypothesis is supplied. -/
theorem gaussian_psd_quadratic_concentration (B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => stdGaussian E)) {g |
      gaussianArrayQuadratic B N g - Matrix.trace B <
        -2 * Real.sqrt (Posterior.frobeniusSq B) * Real.sqrt (t / N) ∨
      2 * Real.sqrt (Posterior.frobeniusSq B) * Real.sqrt (t / N) +
        2 * ‖Posterior.gaussianMatrixLinearMap B‖ * t / N <
        gaussianArrayQuadratic B N g - Matrix.trace B} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have h := gaussian_psd_array_two_sided_tail B hB N hN t ht
  simp_rw [gaussianArrayCenteredQuadratic_eq B N hN] at h
  have hf := array_frobenius_threshold B N t ht
  have hlo : -2 * gaussianArrayFrobenius B N * Real.sqrt t =
      -2 * Real.sqrt (Posterior.frobeniusSq B) * Real.sqrt (t / N) := by nlinarith [hf]
  have hup : 2 * gaussianArrayFrobenius B N * Real.sqrt t + 2 * gaussianArrayOperator B N * t =
      2 * Real.sqrt (Posterior.frobeniusSq B) * Real.sqrt (t / N) +
        2 * ‖Posterior.gaussianMatrixLinearMap B‖ * t / N := by
    unfold gaussianArrayOperator
    rw [mul_assoc 2 (gaussianArrayFrobenius B N), hf]
    ring
  rwa [hlo, hup] at h

end SqrtDiffusion.Tests
