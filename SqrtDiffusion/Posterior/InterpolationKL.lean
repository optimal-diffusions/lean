import SqrtDiffusion.Posterior.InterpolationLogDisk
import SqrtDiffusion.Posterior.PositiveSecondMoment
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Actual likelihood and reverse-KL adapters

This module uses Mathlib's extended-valued KL divergence directly. Finiteness
is proved before converting it to a real log-integral deficit. No competing
divergence or unreviewed source-facing interpolation theorem is introduced.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace SqrtDiffusion.Posterior

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Equivalence in the reference direction makes exponentiated log ratios true RN densities. -/
theorem exp_reverse_llr_eq_rnDeriv (hμν : μ ≪ ν) :
    (fun x => Real.exp (llr ν μ x)) =ᵐ[μ] fun x => (ν.rnDeriv μ x).toReal :=
  exp_llr_of_ac' ν μ hμν

/-- Exponentiated reverse logs are genuinely integrable under the reference law. -/
theorem integrable_exp_reverse_llr (hμν : μ ≪ ν) :
    Integrable (fun x => Real.exp (llr ν μ x)) μ :=
  (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).congr
    (exp_reverse_llr_eq_rnDeriv hμν).symm

/-- Both absolute-continuity directions give exact likelihood normalization. -/
theorem integral_exp_reverse_llr_eq_one (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    (∫ x, Real.exp (llr ν μ x) ∂μ) = 1 := by
  rw [integral_congr_ae (exp_reverse_llr_eq_rnDeriv hμν), Measure.integral_toReal_rnDeriv hνμ]
  simp

/-- Finite reverse KL supplies actual integrability of the chosen reverse log density. -/
theorem integrable_reverse_llr_of_klDiv_ne_top (hfinite : InformationTheory.klDiv μ ν ≠ ∞) :
    Integrable (llr ν μ) μ := by
  obtain ⟨hμν, hInt⟩ := InformationTheory.klDiv_ne_top_iff.mp hfinite
  exact hInt.neg.congr (neg_llr hμν)

/-- The real log deficit is the actual finite reverse KL, after finiteness is established. -/
theorem logIntegralDeficit_reverse_llr_eq_klDiv_toReal
    (hfinite : InformationTheory.klDiv μ ν ≠ ∞) :
    logIntegralDeficit μ (llr ν μ) = (InformationTheory.klDiv μ ν).toReal := by
  obtain ⟨hμν, hInt⟩ := InformationTheory.klDiv_ne_top_iff.mp hfinite
  have hkl := InformationTheory.toReal_klDiv hμν hInt
  have hneg := integral_congr_ae (neg_llr hμν)
  change (∫ x, -llr μ ν x ∂μ) = ∫ x, llr ν μ x ∂μ at hneg
  rw [integral_neg] at hneg
  unfold logIntegralDeficit
  rw [← hneg]
  simpa using hkl.symm

section Family

variable (s : Finset ι) (νs : ι → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (νs i)] in
/-- A finite bound on the extended sum gives actual finiteness of every KL term. -/
theorem klDiv_ne_top_of_sum_le_ofReal {ε : ℝ}
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal ε) :
    ∀ i ∈ s, InformationTheory.klDiv μ (νs i) ≠ ∞ := by
  apply ENNReal.sum_ne_top.mp
  exact (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne

/-- The finite extended sum converts exactly to the sum of actual reverse log deficits. -/
theorem sum_reverse_logIntegralDeficit_eq_toReal_sum_klDiv
    (hfinite : (∑ i ∈ s, InformationTheory.klDiv μ (νs i)) ≠ ∞) :
    (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) =
      (∑ i ∈ s, InformationTheory.klDiv μ (νs i)).toReal := by
  have hi := ENNReal.sum_ne_top.mp hfinite
  rw [ENNReal.toReal_sum hi]
  exact Finset.sum_congr rfl (fun i hi' =>
    logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hi i hi'))

/-- Extended-valued KL smallness gives a real deficit bound only after finiteness is proved. -/
theorem sum_reverse_logIntegralDeficit_le_of_sum_klDiv_le {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤ ENNReal.ofReal ε) :
    (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) ≤ ε := by
  have hfinite := (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  rw [sum_reverse_logIntegralDeficit_eq_toReal_sum_klDiv s νs hfinite]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal hε] using h

end Family

/-- The exponential likelihood constructs exactly the original law. -/
theorem positiveWeightMeasure_exp_reverse_llr_eq (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    positiveWeightMeasure μ (fun x => Real.exp (llr ν μ x)) = ν := by
  calc
    _ = μ.withDensity (ν.rnDeriv μ) := by
      apply withDensity_congr_ae
      filter_upwards [exp_reverse_llr_eq_rnDeriv hμν, Measure.rnDeriv_lt_top ν μ] with x hx hfinite
      rw [hx, ENNReal.ofReal_toReal hfinite.ne]
    _ = ν := Measure.withDensity_rnDeriv_eq ν μ hνμ

/-- Actual weighted observable integrability is equivalent to integrability under the original law. -/
theorem integrable_exp_reverse_llr_smul_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Ω → E)
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    Integrable (fun x => Real.exp (llr ν μ x) • V x) μ ↔ Integrable V ν := by
  have heq : (fun x => Real.exp (llr ν μ x) • V x) =ᵐ[μ]
      fun x => (ν.rnDeriv μ x).toReal • V x := by
    filter_upwards [exp_reverse_llr_eq_rnDeriv hμν] with x hx
    rw [hx]
  rw [integrable_congr heq]
  exact integrable_rnDeriv_smul_iff hνμ

/-- Actual complete-vector expectations change measure with the likelihood.

The observable's integrability is explicit and transfers to the weighted integrand.
-/
theorem integral_exp_reverse_llr_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (V : Ω → E)
    (hV : Integrable V ν) (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    Integrable (fun x => Real.exp (llr ν μ x) • V x) μ ∧
      (∫ x, Real.exp (llr ν μ x) • V x ∂μ) = ∫ x, V x ∂ν := by
  refine ⟨(integrable_exp_reverse_llr_smul_iff V hμν hνμ).mpr hV, ?_⟩
  calc
    _ = ∫ x, (ν.rnDeriv μ x).toReal • V x ∂μ := integral_congr_ae (by
      filter_upwards [exp_reverse_llr_eq_rnDeriv hμν] with x hx
      rw [hx])
    _ = _ := integral_rnDeriv_smul hνμ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- A finite sum of measurable positive densities is the corresponding sum of measures. -/
theorem withDensity_finsetSum (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro hf; simp
  | @insert i s hi ih =>
    intro hf
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = f i + fun x => ∑ j ∈ s, f j x := by
      funext x
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [heq, withDensity_add_left (hf i (Finset.mem_insert_self _ _)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

section PositiveMixture

variable (s : Finset ι) (νs : ι → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]

/-- A finite positive likelihood mixture is exactly a finite positive combination of the laws. -/
theorem positiveWeightMeasure_likelihood_mixture (α₀ : ℝ) (α : ι → ℝ)
    (hα₀ : 0 ≤ α₀) (hα : ∀ i ∈ s, 0 ≤ α i)
    (hμν : ∀ i ∈ s, μ ≪ νs i) (hνμ : ∀ i ∈ s, νs i ≪ μ) :
    positiveWeightMeasure μ (fun x => α₀ + ∑ i ∈ s, α i * Real.exp (llr (νs i) μ x)) =
      ENNReal.ofReal α₀ • μ + ∑ i ∈ s, ENNReal.ofReal (α i) • νs i := by
  have hsum (x : Ω) : 0 ≤ ∑ i ∈ s, α i * Real.exp (llr (νs i) μ x) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hα i hi) (Real.exp_nonneg _))
  have heq : (fun x => ENNReal.ofReal (α₀ + ∑ i ∈ s, α i * Real.exp (llr (νs i) μ x))) =
      (fun _ => ENNReal.ofReal α₀) +
        fun x => ∑ i ∈ s, ENNReal.ofReal (α i) * ENNReal.ofReal (Real.exp (llr (νs i) μ x)) := by
    funext x
    rw [ENNReal.ofReal_add hα₀ (hsum x), ENNReal.ofReal_sum_of_nonneg
      (fun i hi => mul_nonneg (hα i hi) (Real.exp_nonneg _))]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => ENNReal.ofReal_mul (hα i hi))
  have hfs (i : ι) (_hi : i ∈ s) : Measurable (fun x =>
      ENNReal.ofReal (α i) * ENNReal.ofReal (Real.exp (llr (νs i) μ x))) :=
    measurable_const.mul ((measurable_llr (νs i) μ).exp.ennreal_ofReal)
  rw [positiveWeightMeasure, heq, withDensity_add_left measurable_const, withDensity_const,
    withDensity_finsetSum s (fun i x => ENNReal.ofReal (α i) *
      ENNReal.ofReal (Real.exp (llr (νs i) μ x))) hfs]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hlik := positiveWeightMeasure_exp_reverse_llr_eq (hμν i hi) (hνμ i hi)
  change μ.withDensity (ENNReal.ofReal (α i) •
    (fun x => ENNReal.ofReal (Real.exp (llr (νs i) μ x)))) = _
  rw [withDensity_smul _ ((measurable_llr (νs i) μ).exp.ennreal_ofReal)]
  rw [show μ.withDensity (fun x => ENNReal.ofReal (Real.exp (llr (νs i) μ x))) = νs i from hlik]

/-- Positive density domination is an actual measure comparison with the original laws. -/
theorem positiveWeightMeasure_le_likelihood_mixture (f : Ω → ℝ) (α₀ : ℝ) (α : ι → ℝ)
    (hα₀ : 0 ≤ α₀) (hα : ∀ i ∈ s, 0 ≤ α i)
    (hμν : ∀ i ∈ s, μ ≪ νs i) (hνμ : ∀ i ∈ s, νs i ≪ μ)
    (hdom : ∀ᵐ x ∂μ, f x ≤ α₀ + ∑ i ∈ s, α i * Real.exp (llr (νs i) μ x)) :
    positiveWeightMeasure μ f ≤ ENNReal.ofReal α₀ • μ +
      ∑ i ∈ s, ENNReal.ofReal (α i) • νs i := by
  rw [← positiveWeightMeasure_likelihood_mixture s νs α₀ α hα₀ hα hμν hνμ]
  exact withDensity_mono (by filter_upwards [hdom] with x hx; exact ENNReal.ofReal_le_ofReal hx)

/-- Both positive powers of the normalized complex interpolation density are dominated
by explicit finite positive combinations of the original probability laws. -/
theorem normalized_likelihood_interpolation_measure_domination (σ : ι → ℂ)
    (hνμ : ∀ i ∈ s, νs i ≪ μ)
    (hfinite : ∀ i ∈ s, InformationTheory.klDiv μ (νs i) ≠ ∞)
    (K : ℝ) (hK : 0 ≤ K) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1)
    (hsmall : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal) ≤ 1 / 2) :
    positiveWeightMeasure μ (fun x => ‖normalizedDensity μ
      (interpolationWeight s σ (fun i => llr (νs i) μ)) x‖) ≤
        ENNReal.ofReal (2 * (1 - ∑ i ∈ s, (σ i).re)) • μ +
          ∑ i ∈ s, ENNReal.ofReal (2 * (σ i).re) • νs i ∧
    positiveWeightMeasure μ (fun x => ‖normalizedDensity μ
      (interpolationWeight s σ (fun i => llr (νs i) μ)) x‖ ^ 2) ≤
        ENNReal.ofReal (4 * (1 - 2 * ∑ i ∈ s, (σ i).re)) • μ +
          ∑ i ∈ s, ENNReal.ofReal (8 * (σ i).re) • νs i := by
  have hμν (i : ι) (hi : i ∈ s) : μ ≪ νs i :=
    (InformationTheory.klDiv_ne_top_iff.mp (hfinite i hi)).1
  have hlogs (i : ι) (hi : i ∈ s) := integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnorm (i : ι) (hi : i ∈ s) := integral_exp_reverse_llr_eq_one (hμν i hi) (hνμ i hi)
  have hsum : (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) =
      ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  have hsmall' : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (llr (νs i) μ)) ≤ 1 / 2 := by rw [hsum]; exact hsmall
  have hpoint (x : Ω) := normalized_interpolationWeight_domination s σ
    (fun i => llr (νs i) μ) (fun i _ => measurable_llr _ _) hlogs hnorm K hK hre him hcap hsmall' x
  constructor
  · apply positiveWeightMeasure_le_likelihood_mixture s νs _
      (2 * (1 - ∑ i ∈ s, (σ i).re)) (fun i => 2 * (σ i).re)
      (by linarith) (fun i hi => mul_nonneg (by norm_num) (hre i hi)) hμν hνμ
    exact Filter.Eventually.of_forall (fun x => (hpoint x).1.trans (by
      apply le_of_eq
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)))
  · apply positiveWeightMeasure_le_likelihood_mixture s νs _
      (4 * (1 - 2 * ∑ i ∈ s, (σ i).re)) (fun i => 8 * (σ i).re)
      (by linarith) (fun i hi => mul_nonneg (by norm_num) (hre i hi)) hμν hνμ
    exact Filter.Eventually.of_forall (fun x => (hpoint x).2.trans (by
      apply le_of_eq
      calc
        _ = 4 * (1 - 2 * ∑ i ∈ s, (σ i).re) +
            8 * ∑ i ∈ s, (σ i).re * Real.exp (llr (νs i) μ x) := by ring
        _ = _ := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)))

end PositiveMixture

end SqrtDiffusion.Posterior
