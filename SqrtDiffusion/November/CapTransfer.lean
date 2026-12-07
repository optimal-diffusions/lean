import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.HellingerContraction
import SqrtDiffusion.Probability.TotalVariationDensity

open MeasureTheory Set

namespace SqrtDiffusion.November

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Zero X]

/-- Apply the manuscript's visit cap to an uncapped history. -/
def cappedOutput (K : Ω → ℕ) (M : ℕ) (out : Ω → X) (ω : Ω) : X :=
  if K ω ≤ M then out ω else 0

theorem measurable_cappedOutput {K : Ω → ℕ} (hK : Measurable K) (M : ℕ)
    {out : Ω → X} (hout : Measurable out) : Measurable (cappedOutput K M out) :=
  hout.piecewise (measurableSet_le hK measurable_const) measurable_const

/-- Both output maps are evaluated on the same exact history. -/
theorem terminal_cap_tv (P : Measure Ω) [IsProbabilityMeasure P]
    {K : Ω → ℕ} (hK : Measurable K) (M : ℕ) {out : Ω → X} (hout : Measurable out) :
    totalVariationDistance (P.map out) (P.map (cappedOutput K M out)) ≤
      P.real {ω | M < K ω} := by
  apply totalVariationDistance_le_of_forall
  intro s hs
  rw [map_measureReal_apply hout hs, map_measureReal_apply (measurable_cappedOutput hK M hout) hs]
  let bad := {ω | M < K ω}
  have bound {a b : Set Ω} (hab : a ⊆ b ∪ bad) : P.real a ≤ P.real b + P.real bad :=
    (measureReal_mono hab).trans (measureReal_union_le _ _)
  have forward : out ⁻¹' s ⊆ cappedOutput K M out ⁻¹' s ∪ bad := by
    intro ω h
    by_cases hk : K ω ≤ M
    · exact Or.inl (by simpa [cappedOutput, hk] using h)
    · exact Or.inr (lt_of_not_ge hk)
  have backward : cappedOutput K M out ⁻¹' s ⊆ out ⁻¹' s ∪ bad := by
    intro ω h
    by_cases hk : K ω ≤ M
    · exact Or.inl (by simpa [cappedOutput, hk] using h)
    · exact Or.inr (lt_of_not_ge hk)
  exact abs_le.mpr ⟨by linarith [bound backward], by linarith [bound forward]⟩

/-- Lemma cap-transfer, with the target and returned laws as literal pushforwards. -/
theorem cap_transfer (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K : Ω → ℕ} (hK : Measurable K) (M : ℕ) {out : Ω → X} (hout : Measurable out) :
    squaredHellinger (P.map out) (Q.map (cappedOutput K M out)) ≤
      2 * squaredHellinger P Q + 4 * P.real {ω | M < K ω} := by
  let A := P.map out
  let B := P.map (cappedOutput K M out)
  let D := Q.map (cappedOutput K M out)
  have hAB : squaredHellinger A B ≤ 2 * P.real {ω | M < K ω} :=
    (squaredHellinger_le_two_mul_totalVariationDistance A B).trans
      (mul_le_mul_of_nonneg_left (terminal_cap_tv P hK M hout) (by norm_num))
  have hBD : squaredHellinger B D ≤ squaredHellinger P Q :=
    squaredHellinger_map_le P Q _ (measurable_cappedOutput hK M hout)
  have tri := sqrt_squaredHellinger_triangle A B D
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) tri 2
  change squaredHellinger A D ≤ _
  nlinarith [Real.sq_sqrt (squaredHellinger_nonneg A B),
    Real.sq_sqrt (squaredHellinger_nonneg B D), Real.sq_sqrt (squaredHellinger_nonneg A D),
    sq_nonneg (Real.sqrt (squaredHellinger A B) - Real.sqrt (squaredHellinger B D))]

end SqrtDiffusion.November
