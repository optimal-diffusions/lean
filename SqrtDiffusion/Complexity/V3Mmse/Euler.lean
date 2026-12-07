import SqrtDiffusion.Complexity.V3Mmse.Increment
import SqrtDiffusion.Complexity.EulerPosteriorEntropy

/-! # Posterior change along an Euler step (`lem:euler-posterior-kl`)

For `v = e^τ` and `T(z) = z + (v-1) m_s(z)` (`Posterior.eulerMap`),
`E_{z∼q_s} KL(ν_{s,z} ‖ ν_{s+τ,T(z)}) ≤ (v-1)²/2 · 𝒞₁(s) + (v-1) Δ_τ(s)`.

The pointwise identity `KL + log(q_s(z)/(q_{s+τ}(T z) det DT(z))) = (v²-1)/2 tr C_s - log det(I+(v-1)C_s)`
is `Complexity.eulerPosteriorKL_add_densityLogRatio`. The eigenvalue inequality
`x - log(1+x) ≤ x²/(1+x)`, in the form `tr B - log det(I+B) ≤ tr 𝒮_1(B)`, and
`(v-1) tr 𝒮_{v-1} ≤ (v²-1) tr 𝒮_{v²-1}` bound the right side by
`(v-1)²/2 tr C_s + (v-1) tr[(v²-1) 𝒮_{v²-1}(C_s)]`; Gibbs' inequality
(`∫ log density ratio ≥ 0` since `T` is injective) removes the density term, and
`mul_integral_trace_Smat_le_mmseDecrement` bounds the remaining integral by `Δ_τ(s)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

lemma Smat_one_smul (a : ℝ) (A : Matrix ι ι ℝ) : Smat 1 (a • A) = (a ^ 2) • Smat a A := by
  unfold Smat
  rw [one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, Matrix.smul_mul]

/-- The pointwise upper bound for the Euler posterior KL plus density log ratio. -/
theorem eulerPosteriorKL_add_densityLogRatio_le_Smat (s τ : ℝ) (hτ : 0 ≤ τ)
    (z : EuclideanSpace ℝ ι) :
    eulerPosteriorKL prior s τ z + eulerDensityLogRatio prior s τ z ≤
      (Real.exp τ - 1) ^ 2 / 2 * Matrix.trace (Posterior.channelCovMat prior s z) +
        (Real.exp τ - 1) * ((Real.exp (2 * τ) - 1) *
          Matrix.trace (Smat (Real.exp (2 * τ) - 1) (Posterior.channelCovMat prior s z))) := by
  have hF1 := eulerPosteriorKL_add_densityLogRatio prior s τ hτ z
  rw [Posterior.det_eulerJacobian] at hF1
  rw [hF1]
  set A := Posterior.channelCovMat prior s z with hAdef
  have hA : A.PosSemidef := Posterior.channelCovMat_posSemidef prior s z
  set a := Real.exp τ - 1 with hadef
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp hτ)
  have hB : (a • A).PosSemidef := hA.smul ha
  have hlog := trace_sub_log_det_le hB
  rw [Smat_one_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hlog
  have hexp : Real.exp τ ^ 2 - 1 = a ^ 2 + 2 * a := by
    rw [hadef]
    ring
  have hexp2 : Real.exp (2 * τ) - 1 = a * (a + 2) := by
    have : Real.exp (2 * τ) = Real.exp τ ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
    rw [this, hadef]
    ring
  have hat : a ≤ Real.exp (2 * τ) - 1 := by
    rw [hexp2]
    nlinarith [mul_nonneg ha ha]
  have hmul := mul_trace_Smat_le hA ha hat
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_left hmul ha]


/-- The pointwise remainder `(v-1)²/2 tr C_s + (v-1) · (v²-1) tr 𝒮_{v²-1}(C_s)`, `v = e^τ`. -/
def eulerRemainder (s τ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (Real.exp τ - 1) ^ 2 / 2 * Matrix.trace (Posterior.channelCovMat prior s z) +
    (Real.exp τ - 1) * ((Real.exp (2 * τ) - 1) *
      Matrix.trace (Smat (Real.exp (2 * τ) - 1) (Posterior.channelCovMat prior s z)))

lemma exp_two_mul_sub_one_pos {τ : ℝ} (hτ : 0 < τ) : 0 < Real.exp (2 * τ) - 1 := by
  linarith [two_mul_le_exp_two_mul_sub_one τ]

lemma eulerRemainder_nonneg (s τ : ℝ) (hτ : 0 < τ) (z : EuclideanSpace ℝ ι) :
    0 ≤ eulerRemainder prior s τ z := by
  have ha : 0 ≤ Real.exp τ - 1 := sub_nonneg.mpr (Real.one_le_exp hτ.le)
  have ht := exp_two_mul_sub_one_pos hτ
  unfold eulerRemainder
  have h1 : 0 ≤ Matrix.trace (Posterior.channelCovMat prior s z) := by
    rw [Posterior.trace_channelCovMat]
    exact Channel.trace_posteriorCovariance_nonneg prior s z
  have h2 := trace_Smat_nonneg (Posterior.channelCovMat_posSemidef prior s z) ht.le
  positivity

lemma integrable_eulerRemainder (s τ : ℝ) (hτ : 0 < τ) :
    Integrable (eulerRemainder prior s τ) (Channel.outputLaw prior s) := by
  have h1 : Integrable (fun z : EuclideanSpace ℝ ι =>
      Matrix.trace (Posterior.channelCovMat prior s z)) (Channel.outputLaw prior s) := by
    simp_rw [Posterior.trace_channelCovMat]
    exact Channel.integrable_trace_posteriorCovariance prior s
  exact (h1.const_mul _).add (((integrable_trace_Smat prior s (exp_two_mul_sub_one_pos hτ)).const_mul _).const_mul _)

/-- The integral of the remainder is at most `(v-1)²/2 𝒞₁(s) + (v-1) Δ_τ(s)`. -/
lemma integral_eulerRemainder_le (s τ : ℝ) (hτ : 0 < τ) :
    ∫ z, eulerRemainder prior s τ z ∂Channel.outputLaw prior s ≤
      (Real.exp τ - 1) ^ 2 / 2 * mmse prior s + (Real.exp τ - 1) * mmseDecrement prior τ s := by
  have ha : 0 ≤ Real.exp τ - 1 := sub_nonneg.mpr (Real.one_le_exp hτ.le)
  have ht := exp_two_mul_sub_one_pos hτ
  have h1 : Integrable (fun z : EuclideanSpace ℝ ι =>
      Matrix.trace (Posterior.channelCovMat prior s z)) (Channel.outputLaw prior s) := by
    simp_rw [Posterior.trace_channelCovMat]
    exact Channel.integrable_trace_posteriorCovariance prior s
  have h2 := integrable_trace_Smat prior s ht
  unfold eulerRemainder
  rw [integral_add (h1.const_mul _) ((h2.const_mul _).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  have hm : ∫ z, Matrix.trace (Posterior.channelCovMat prior s z) ∂Channel.outputLaw prior s =
      mmse prior s := by
    simp_rw [Posterior.trace_channelCovMat]
    rfl
  rw [hm]
  have := mul_integral_trace_Smat_le_mmseDecrement prior s hτ
  nlinarith [mul_le_mul_of_nonneg_left this ha]


omit [DecidableEq ι] in
lemma eulerPosteriorKL_nonneg (s τ : ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ eulerPosteriorKL prior s τ z := ENNReal.toReal_nonneg

lemma eulerPosteriorKL_add_densityLogRatio_le_remainder' (s τ : ℝ) (hτ : 0 < τ)
    (z : EuclideanSpace ℝ ι) :
    eulerPosteriorKL prior s τ z + eulerDensityLogRatio prior s τ z ≤ eulerRemainder prior s τ z :=
  eulerPosteriorKL_add_densityLogRatio_le_Smat prior s τ hτ.le z

/-- The density log ratio is integrable over the whole starting law. -/
lemma integrable_eulerDensityLogRatio_univ (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ) :
    Integrable (eulerDensityLogRatio prior s τ) (Channel.outputLaw prior s) := by
  have hexp : Integrable (fun z => Real.exp (-eulerDensityLogRatio prior s τ z))
      (Channel.outputLaw prior s) := by
    have := integrable_exp_neg_eulerDensityLogRatio prior hprior s τ hτ.le MeasurableSet.univ
    rwa [IntegrableOn, Measure.restrict_univ] at this
  refine ((integrable_eulerRemainder prior s τ hτ).add hexp).mono'
    (measurable_eulerDensityLogRatio prior hprior s τ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hrem := eulerRemainder_nonneg prior s τ hτ z
  have hkl := eulerPosteriorKL_nonneg prior s τ z
  have hle := eulerPosteriorKL_add_densityLogRatio_le_remainder' prior s τ hτ z
  have he := Real.add_one_le_exp (-eulerDensityLogRatio prior s τ z)
  have hep := Real.exp_pos (-eulerDensityLogRatio prior s τ z)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  rcases le_total 0 (eulerDensityLogRatio prior s τ z) with hn | hn
  · rw [abs_of_nonneg hn]
    linarith
  · rw [abs_of_nonpos hn]
    linarith

/-- Gibbs' inequality for the Euler map: the density log ratio has non-negative integral. -/
lemma integral_eulerDensityLogRatio_nonneg (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ) :
    0 ≤ ∫ z, eulerDensityLogRatio prior s τ z ∂Channel.outputLaw prior s := by
  have hi := integrable_eulerDensityLogRatio_univ prior hprior s τ hτ
  have he : Integrable (fun z => Real.exp (-eulerDensityLogRatio prior s τ z))
      (Channel.outputLaw prior s) := by
    have := integrable_exp_neg_eulerDensityLogRatio prior hprior s τ hτ.le MeasurableSet.univ
    rwa [IntegrableOn, Measure.restrict_univ] at this
  have hmass : (∫ z, Real.exp (-eulerDensityLogRatio prior s τ z) ∂Channel.outputLaw prior s) ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞)
      (show (∫⁻ z, ENNReal.ofReal (Real.exp (-eulerDensityLogRatio prior s τ z))
        ∂Channel.outputLaw prior s) ≤ 1 from by
          have := lintegral_exp_neg_eulerDensityLogRatio prior hprior s τ hτ.le (S := Set.univ)
            MeasurableSet.univ
          rw [Measure.restrict_univ] at this
          exact this.le.trans prob_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal he (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun z => (Real.exp_pos _).le), ENNReal.toReal_one] at h
    exact h
  have hm := integral_mono ((integrable_const (1 : ℝ)).sub he) hi (fun z => by
    have hh := Real.add_one_le_exp (-eulerDensityLogRatio prior s τ z)
    dsimp
    linarith)
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (integrable_const 1) he, integral_const] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  linarith

lemma integrable_eulerPosteriorKL_univ (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ) :
    Integrable (eulerPosteriorKL prior s τ) (Channel.outputLaw prior s) := by
  refine ((integrable_eulerRemainder prior s τ hτ).add
    (integrable_eulerDensityLogRatio_univ prior hprior s τ hτ).abs).mono'
    (measurable_eulerPosteriorKL prior hprior s τ hτ.le).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hkl := eulerPosteriorKL_nonneg prior s τ z
  have hle := eulerPosteriorKL_add_densityLogRatio_le_remainder' prior s τ hτ z
  rw [Real.norm_eq_abs, abs_of_nonneg hkl]
  dsimp only [Pi.add_apply]
  linarith [neg_abs_le (eulerDensityLogRatio prior s τ z), abs_nonneg (eulerDensityLogRatio prior s τ z)]

/-- **`lem:euler-posterior-kl`.** For `0 < τ`, `v = e^τ` and `T(z) = z + (v-1) m_s(z)`:
`E_{z∼q_s} KL(ν_{s,z} ‖ ν_{s+τ,T(z)}) ≤ (v-1)²/2 · 𝒞₁(s) + (v-1) Δ_τ(s)`. -/
theorem euler_posterior_kl (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ) :
    ∫ z, eulerPosteriorKL prior s τ z ∂Channel.outputLaw prior s ≤
      (Real.exp τ - 1) ^ 2 / 2 * mmse prior s + (Real.exp τ - 1) * mmseDecrement prior τ s := by
  have hi := integrable_eulerPosteriorKL_univ prior hprior s τ hτ
  have hl := integrable_eulerDensityLogRatio_univ prior hprior s τ hτ
  have hm := integral_mono (hi.add hl) (integrable_eulerRemainder prior s τ hτ)
    (fun z => eulerPosteriorKL_add_densityLogRatio_le_remainder' prior s τ hτ z)
  simp only [Pi.add_apply] at hm
  rw [integral_add hi hl] at hm
  have hg := integral_eulerDensityLogRatio_nonneg prior hprior s τ hτ
  have hr := integral_eulerRemainder_le prior s τ hτ
  linarith


/-- `e^τ - 1 ≤ 3τ` for `0 ≤ τ ≤ 1`. -/
lemma exp_sub_one_le_three_mul {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : Real.exp τ - 1 ≤ 3 * τ := by
  have h1 := Real.add_one_le_exp (-τ)
  have h2 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp τ ≤ 3 := by
    have := Real.exp_le_exp.mpr hτ1
    have := Real.exp_one_lt_d9
    linarith
  have h4 : 0 < Real.exp τ := Real.exp_pos τ
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]

/-- The `≲` form of `eq:euler-posterior-kl`: `≤ 5 τ² D + 3 τ Δ_τ(s)` for `0 < τ ≤ 1` and `𝒞₁(s) ≤ D`,
in particular `≲ τ² d⋆ + τ Δ_τ(s)`. -/
theorem euler_posterior_kl_le (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {D : ℝ} (hD : mmse prior s ≤ D) :
    ∫ z, eulerPosteriorKL prior s τ z ∂Channel.outputLaw prior s ≤
      5 * τ ^ 2 * D + 3 * τ * mmseDecrement prior τ s := by
  refine (euler_posterior_kl prior hprior s τ hτ).trans ?_
  have ha : 0 ≤ Real.exp τ - 1 := sub_nonneg.mpr (Real.one_le_exp hτ.le)
  have ha3 := exp_sub_one_le_three_mul hτ.le hτ1
  have hΔ := mmseDecrement_nonneg prior s hτ
  have hm0 := mmse_nonneg prior s
  have h1 : (Real.exp τ - 1) ^ 2 / 2 * mmse prior s ≤ 5 * τ ^ 2 * D := by
    have : (Real.exp τ - 1) ^ 2 ≤ 9 * τ ^ 2 := by nlinarith
    calc (Real.exp τ - 1) ^ 2 / 2 * mmse prior s ≤ (9 * τ ^ 2) / 2 * mmse prior s := by gcongr
      _ ≤ (9 * τ ^ 2) / 2 * D := by gcongr
      _ ≤ 5 * τ ^ 2 * D := by
        have : 0 ≤ τ ^ 2 * D := mul_nonneg (sq_nonneg τ) (hm0.trans hD)
        nlinarith
  have h2 : (Real.exp τ - 1) * mmseDecrement prior τ s ≤ 3 * τ * mmseDecrement prior τ s :=
    mul_le_mul_of_nonneg_right ha3 hΔ
  linarith

/-- `lem:euler-posterior-kl` with the intrinsic dimension bound: for `s + τ ≤ -½ log δ`. -/
theorem euler_posterior_kl_le_intrinsic (hprior : MemLp id 2 prior) {s τ δ dstar : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hs : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) :
    ∫ z, eulerPosteriorKL prior s τ z ∂Channel.outputLaw prior s ≤
      2560 * τ ^ 2 * dstar + 3 * τ * mmseDecrement prior τ s :=
  by
  have := euler_posterior_kl_le prior hprior s τ hτ hτ1 (mmse_le_of_intrinsic_le prior hδ hs hd)
  have hdnn : 0 ≤ dstar := (Channel.one_le_intrinsicDimension (Fintype.card ι) δ prior.support).trans' zero_le_one |>.trans hd
  nlinarith [this]

/-- The remark after `lem:euler-posterior-kl`: the integrand is non-negative, so the same bound
holds for the starting measure restricted to any measure `ϖ ≤ q_s`. -/
theorem euler_posterior_kl_restrict (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ)
    {ϖ : Measure (EuclideanSpace ℝ ι)} (hϖ : ϖ ≤ Channel.outputLaw prior s) :
    ∫ z, eulerPosteriorKL prior s τ z ∂ϖ ≤
      (Real.exp τ - 1) ^ 2 / 2 * mmse prior s + (Real.exp τ - 1) * mmseDecrement prior τ s :=
  (integral_mono_measure hϖ (Filter.Eventually.of_forall (eulerPosteriorKL_nonneg prior s τ))
    (integrable_eulerPosteriorKL_univ prior hprior s τ hτ)).trans
    (euler_posterior_kl prior hprior s τ hτ)

/-- Restriction to a measurable set of starting points. -/
theorem euler_posterior_kl_restrict_set (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ)
    (S : Set (EuclideanSpace ℝ ι)) :
    ∫ z in S, eulerPosteriorKL prior s τ z ∂Channel.outputLaw prior s ≤
      (Real.exp τ - 1) ^ 2 / 2 * mmse prior s + (Real.exp τ - 1) * mmseDecrement prior τ s :=
  euler_posterior_kl_restrict prior hprior s τ hτ Measure.restrict_le_self

/-- A measure dominated by a constant multiple of `q_s` (e.g. the restricted query measure
`μ^res ≤ C_dom q`): the bound is multiplied by the constant. -/
theorem euler_posterior_kl_restrict_smul (hprior : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 < τ)
    {ϖ : Measure (EuclideanSpace ℝ ι)} {c : NNReal} (hϖ : ϖ ≤ (c : ℝ≥0∞) • Channel.outputLaw prior s) :
    ∫ z, eulerPosteriorKL prior s τ z ∂ϖ ≤
      c * ((Real.exp τ - 1) ^ 2 / 2 * mmse prior s + (Real.exp τ - 1) * mmseDecrement prior τ s) := by
  have hi : Integrable (eulerPosteriorKL prior s τ) ((c : ℝ≥0∞) • Channel.outputLaw prior s) :=
    (integrable_eulerPosteriorKL_univ prior hprior s τ hτ).smul_measure ENNReal.coe_ne_top
  refine (integral_mono_measure hϖ (Filter.Eventually.of_forall (eulerPosteriorKL_nonneg prior s τ)) hi).trans ?_
  rw [integral_smul_measure, ENNReal.coe_toReal]
  exact mul_le_mul_of_nonneg_left (euler_posterior_kl prior hprior s τ hτ) c.coe_nonneg

end SqrtDiffusion.Complexity.V3Mmse
