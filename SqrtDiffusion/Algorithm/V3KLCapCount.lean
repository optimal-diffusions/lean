import SqrtDiffusion.Algorithm.V3KLHellinger

/-! # The expected count under a cap from the event transfer of the comparison lemma
(`top_down_proof.tex`, Section 8.2, proof of `prop:hellinger-cap`, "Expected count")

`docs/implementation/V3-kl-cap.md`.

The proof of `prop:hellinger-cap` bounds the expected count of the implementation by a coupling of the comparison
process with the switched law `𝖱`.  The concrete sampler does not need this coupling: the event transfer
`𝖰(A) ≤ 2𝖯(A) + 2ε₁ + 14ε₂` of `lem:hybrid-comparison` (`V3Comparison.hybrid_comparison`) applied to the events
`{𝒬 > k}`, `k < M`, together with `𝒬 ≤ M` under `𝖰` (budget rule), gives
`E_𝖰 𝒬 ≤ 2 E_𝖯 𝒬 + M(2ε₁ + 14ε₂)`.  The price is the term `2 M ε₁` instead of `M ε_exc`; it is controlled by
`M min{1, V₀/(M - W₀)²} ≤ W₀ + √V₀` (`mul_min_le`).
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

/-- **The expected count from the event transfer**: if `Q(A) ≤ 2P(A) + δ` for every measurable event, the count is at most
`M` `Q`-almost surely and `E_P cnt ≤ G`, then `E_Q cnt ≤ 2G + M δ`. -/
theorem expectedCount_le_of_transfer {Ξ : Type*} [MeasurableSpace Ξ] {P Q : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {cnt : Ξ → ℕ} (hcnt : Measurable cnt) {M : ℕ}
    (hcap : ∀ᵐ x ∂Q, cnt x ≤ M) {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ∀ A : Set Ξ, MeasurableSet A → Q.real A ≤ 2 * P.real A + δ) {G : ℝ}
    (hP : ∫⁻ x, (cnt x : ℝ≥0∞) ∂P ≤ ENNReal.ofReal G) :
    ∫⁻ x, (cnt x : ℝ≥0∞) ∂Q ≤ 2 * ENNReal.ofReal G + (M : ℝ≥0∞) * ENNReal.ofReal δ := by
  have hmeas : ∀ k : ℕ, MeasurableSet {x | k < cnt x} := fun k =>
    measurableSet_lt measurable_const hcnt
  have hev : ∀ k : ℕ, Q {x | k < cnt x} ≤ 2 * P {x | k < cnt x} + ENNReal.ofReal δ := by
    intro k
    have h := htr _ (hmeas k)
    calc Q {x | k < cnt x} = ENNReal.ofReal (Q.real {x | k < cnt x}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * P.real {x | k < cnt x} + δ) := ENNReal.ofReal_le_ofReal h
      _ = 2 * P {x | k < cnt x} + ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_mul (by norm_num),
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          simp
  rw [CapComparison.lintegral_cnt_eq_sum hcnt hcap]
  calc ∑ k ∈ Finset.range M, Q {x | k < cnt x}
      ≤ ∑ k ∈ Finset.range M, (2 * P {x | k < cnt x} + ENNReal.ofReal δ) :=
        Finset.sum_le_sum fun k _ => hev k
    _ = 2 * ∑ k ∈ Finset.range M, P {x | k < cnt x} + (M : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ 2 * ENNReal.ofReal G + (M : ℝ≥0∞) * ENNReal.ofReal δ := by
        gcongr
        exact (CapComparison.sum_le_lintegral_cnt hcnt M).trans hP

/-- `M min{1, V₀/(M - W₀)²} ≤ W₀ + √V₀` for `M > W₀`: if `M - W₀ ≤ √V₀` then `M ≤ W₀ + √V₀`; otherwise
`M V₀/(M - W₀)² = W₀ (√V₀/a)² + √V₀ (√V₀/a) ≤ W₀ + √V₀`, `a = M - W₀`. -/
theorem mul_min_le {M W0 V0 : ℝ} (hW0 : 0 ≤ W0) (hV0 : 0 ≤ V0) (hM : W0 < M) :
    M * min 1 (V0 / (M - W0) ^ 2) ≤ W0 + Real.sqrt V0 := by
  set a := M - W0 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hMa : M = W0 + a := by rw [ha]; ring
  set s := Real.sqrt V0 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = V0 := Real.sq_sqrt hV0
  rw [hMa]
  by_cases hle : a ≤ s
  · calc (W0 + a) * min 1 (V0 / a ^ 2) ≤ (W0 + a) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ W0 + s := by linarith
  · replace hle := not_le.1 hle
    have hr : s / a ≤ 1 := by rw [div_le_one ha0]; exact hle.le
    have hr0 : 0 ≤ s / a := by positivity
    have e : V0 / a ^ 2 = (s / a) ^ 2 := by rw [div_pow, hss]
    calc (W0 + a) * min 1 (V0 / a ^ 2) ≤ (W0 + a) * (V0 / a ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = W0 * (s / a) ^ 2 + s * (s / a) := by
          rw [e]; field_simp
      _ ≤ W0 * 1 + s * 1 := by
          have h1 : (s / a) ^ 2 ≤ 1 := by nlinarith
          gcongr
      _ = W0 + s := by ring

end SqrtDiffusion.Algorithm.V3KL
