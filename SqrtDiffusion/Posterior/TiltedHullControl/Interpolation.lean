import SqrtDiffusion.Posterior.TiltedHullControl.Core
import SqrtDiffusion.Posterior.InterpolationSmallness

/-!
# T3's posterior interpolation as a `HullDomination`

The normalized complex interpolation likelihood `H₀` of `lem:posterior-interpolation`
(`normalizedDensity μ (interpolationWeight s σ (llr ν_i μ))`) with sector coefficients `σ_i`
and small total reverse KL is pointwise dominated by `2 (1-σ̄) + 2 ∑ σ̄_i e^{ℓ_i}` and its
square by `4 (1-2σ̄) + 8 ∑ α_i e^{ℓ_i}` (T3: `normalized_interpolationWeight_domination`).
We express this as a `HullDomination` over the index set `Option κ` (base law and tested laws)
with `C₁ = 2`, `C₂ = 4`.  The tested law of the density `e^{ℓ_i}` is `ν_i`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace SqrtDiffusion.Posterior

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hypotheses of `lem:posterior-interpolation`: tested posteriors `ν_i ≪ μ`, sector-admissible
coefficients with total real part at most `σ₀ < 1/2`, and the extended reverse KL sum below the
uniform threshold `interpolationUniformKLThreshold K σ₀` of T3. -/
structure InterpolationRegime (μ : Measure Ω) (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω)
    (K σ₀ : ℝ) : Prop where
  absolutelyContinuous : ∀ i ∈ s, νs i ≪ μ
  K_nonneg : 0 ≤ K
  cap : σ₀ < 1 / 2
  re_nonneg : ∀ i ∈ s, 0 ≤ (σ i).re
  im_le : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re
  mass_le : ∑ i ∈ s, (σ i).re ≤ σ₀
  kl_small : ∑ i ∈ s, InformationTheory.klDiv μ (νs i) ≤
    ENNReal.ofReal (interpolationUniformKLThreshold K σ₀)

/-- Weights of the squared domination: `4 (1 - 2σ̄) + 8 ∑ α_i e^{ℓ_i} = 4 ∑ β_k ψ_k`. -/
def interpolationSquareMixtureWeight (s : Finset κ) (σ : κ → ℂ) (i : Option κ) : ℝ :=
  i.elim (1 - 2 * ∑ j ∈ s, (σ j).re) (fun j => 2 * (σ j).re)

theorem interpolationSquareMixtureWeight_sum (s : Finset κ) (σ : κ → ℂ) :
    (∑ i ∈ interpolationMixtureIndex s, interpolationSquareMixtureWeight s σ i) = 1 := by
  simp [interpolationMixtureIndex, interpolationSquareMixtureWeight, Finset.sum_cons,
    Finset.sum_map, ← Finset.mul_sum]

omit [IsProbabilityMeasure μ] in
theorem interpolationSquareMixtureDensity_sum (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω)
    (x : Ω) :
    (∑ i ∈ interpolationMixtureIndex s, interpolationSquareMixtureWeight s σ i *
      interpolationMixtureDensity μ νs i x) =
      1 - 2 * ∑ i ∈ s, (σ i).re + 2 * ∑ i ∈ s, (σ i).re * Real.exp (llr (νs i) μ x) := by
  simp [interpolationMixtureIndex, interpolationSquareMixtureWeight, interpolationMixtureDensity,
    Finset.sum_cons, Finset.sum_map, Finset.mul_sum, mul_assoc]

omit [IsProbabilityMeasure μ] in
/-- The tested law of the base density is `μ`. -/
theorem positiveWeightMeasure_interpolationMixtureDensity_none (νs : κ → Measure Ω) :
    positiveWeightMeasure μ (interpolationMixtureDensity μ νs none) = μ := by
  simp [positiveWeightMeasure, interpolationMixtureDensity]

/-- The tested law of `e^{ℓ_i}` is `ν_i`. -/
theorem positiveWeightMeasure_interpolationMixtureDensity_some (νs : κ → Measure Ω)
    [∀ i, IsProbabilityMeasure (νs i)] {i : κ} (hμν : μ ≪ νs i) (hνμ : νs i ≪ μ) :
    positiveWeightMeasure μ (interpolationMixtureDensity μ νs (some i)) = νs i := by
  exact positiveWeightMeasure_exp_reverse_llr_eq hμν hνμ

omit [IsProbabilityMeasure μ] in
/-- Finite reverse KL gives `μ ≪ ν_i`. -/
theorem InterpolationRegime.reverse_absolutelyContinuous {s : Finset κ} {σ : κ → ℂ}
    {νs : κ → Measure Ω} [∀ i, IsProbabilityMeasure (νs i)] {K σ₀ : ℝ}
    (h : InterpolationRegime μ s σ νs K σ₀) {i : κ} (hi : i ∈ s) : μ ≪ νs i :=
  (InformationTheory.klDiv_ne_top_iff.mp
    ((interpolationUniformKLThreshold_discharge s νs h.K_nonneg h.cap h.kl_small).1 i hi)).1

/-- T3's interpolation likelihood is a `HullDomination` with `C₁ = 2`, `C₂ = 4`. -/
theorem interpolationHullDomination (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω)
    [∀ i, IsProbabilityMeasure (νs i)] {K σ₀ : ℝ} (h : InterpolationRegime μ s σ νs K σ₀) :
    HullDomination μ (interpolationMixtureIndex s) (interpolationMixtureDensity μ νs)
      (interpolationMixtureWeight s σ) (interpolationSquareMixtureWeight s σ) 2 4
      (normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))) := by
  let ℓ : κ → Ω → ℝ := fun i => llr (νs i) μ
  have hfinite := (interpolationUniformKLThreshold_discharge s νs h.K_nonneg h.cap h.kl_small).1
  have hμν (i : κ) (hi : i ∈ s) : μ ≪ νs i := h.reverse_absolutelyContinuous hi
  have hlogs (i : κ) (hi : i ∈ s) : Integrable (ℓ i) μ :=
    integrable_reverse_llr_of_klDiv_ne_top (hfinite i hi)
  have hnorm (i : κ) (hi : i ∈ s) := integral_exp_reverse_llr_eq_one (hμν i hi)
    (h.absolutelyContinuous i hi)
  have hℓmeas (i : κ) (_hi : i ∈ s) : Measurable (ℓ i) := measurable_llr _ _
  have hsum : (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) =
      ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal :=
    Finset.sum_congr rfl (fun i hi => logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i hi))
  have hsmall' : interpolationPartitionConstant K * (∑ i ∈ s, (σ i).re) *
      (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) ≤ 1 / 2 := by
    rw [hsum]
    exact interpolationUniformKLThreshold_partition_small s σ νs h.K_nonneg h.cap h.re_nonneg
      h.mass_le h.kl_small
  have hbar : 0 ≤ ∑ i ∈ s, (σ i).re := Finset.sum_nonneg h.re_nonneg
  have hcap : 2 * ∑ i ∈ s, (σ i).re ≤ 1 := by linarith [h.mass_le, h.cap]
  have hpoint (x : Ω) := normalized_interpolationWeight_domination s σ ℓ hℓmeas hlogs hnorm
    K h.K_nonneg h.re_nonneg h.im_le hcap hsmall' x
  refine
    { measurable := (measurable_interpolationWeight s σ ℓ hℓmeas).div_const _
      psi_measurable := ?_
      psi_nonneg := ?_
      psi_integral := ?_
      alpha_nonneg := ?_
      beta_nonneg := ?_
      alpha_sum := (interpolationMixtureWeight_sum s σ).le
      beta_sum := (interpolationSquareMixtureWeight_sum s σ).le
      one_le_C₁ := by norm_num
      C₂_nonneg := by norm_num
      dom_abs := ?_
      dom_sq := ?_ }
  · intro k _
    cases k with
    | none => exact measurable_const
    | some i => exact (measurable_llr _ _).exp
  · intro k _ x
    cases k with
    | none => exact zero_le_one
    | some i => exact Real.exp_nonneg _
  · intro k hk
    cases k with
    | none => simp [interpolationMixtureDensity]
    | some i =>
      have hi : i ∈ s := by simpa [interpolationMixtureIndex] using hk
      exact hnorm i hi
  · intro k hk
    cases k with
    | none => change 0 ≤ 1 - ∑ i ∈ s, (σ i).re; linarith
    | some i =>
      have hi : i ∈ s := by simpa [interpolationMixtureIndex] using hk
      exact h.re_nonneg i hi
  · intro k hk
    cases k with
    | none => change 0 ≤ 1 - 2 * ∑ i ∈ s, (σ i).re; linarith
    | some i =>
      have hi : i ∈ s := by simpa [interpolationMixtureIndex] using hk
      change 0 ≤ 2 * (σ i).re
      linarith [h.re_nonneg i hi]
  · exact Filter.Eventually.of_forall fun x => by
      rw [show (∑ i ∈ interpolationMixtureIndex s, interpolationMixtureWeight s σ i *
          interpolationMixtureDensity μ νs i x) =
        1 - ∑ i ∈ s, (σ i).re + ∑ i ∈ s, (σ i).re * Real.exp (ℓ i x) from
          interpolationMixtureDensity_sum s σ νs x]
      exact (hpoint x).1
  · exact Filter.Eventually.of_forall fun x => by
      rw [interpolationSquareMixtureDensity_sum s σ νs x]
      exact (hpoint x).2

end SqrtDiffusion.Posterior
