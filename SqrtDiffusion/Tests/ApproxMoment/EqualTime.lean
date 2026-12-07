import SqrtDiffusion.Tests.ApproxMoment.Statistic

/-! # Derived equal-time Jeffreys certificate (`eq:approximate-derived-equal-time`)

At the Euler look-ahead point `x_E` and an auxiliary point `x_E + Δ` (same time `s + log v`),
the equal-time identity `eq:equal-time` and the cancellation of the cache give
`J(ν_aux, ν_E) = v Δ · (ζ_aux − ζ_E)`, with `ζ = v⁻¹ m_u(x) − cache`.  The two second-moment
certificates `|A|_F ≤ B` bound both offsets by `√B`, hence `J ≤ 4 |Δ| √B`.  The identity is
independent of the cache, so it holds for the computed cache `m̂^{cache}`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- `eq:equal-time` with the cache cancelling:
`J(ν_{u,x_E+Δ}, ν_{u,x_E}) = v ⟪Δ, ζ_aux − ζ_E⟫`. -/
theorem approxMom_toReal_jeffreys_equalTime (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : v ≠ 0) (cache xE Δ : E) :
    (jeffreysDiv (Channel.posterior prior (s + Real.log v) (xE + Δ))
      (Channel.posterior prior (s + Real.log v) xE)).toReal =
      v * ⟪Δ, approxMomOffset prior s v cache (xE + Δ) - approxMomOffset prior s v cache xE⟫ := by
  rw [toReal_jeffreys_equalTime]
  have he : Channel.posteriorMean prior (s + Real.log v) (xE + Δ) -
      Channel.posteriorMean prior (s + Real.log v) xE =
      v • (approxMomOffset prior s v cache (xE + Δ) - approxMomOffset prior s v cache xE) := by
    unfold approxMomOffset testedBaseMean
    simp only [sub_sub_sub_cancel_right, smul_sub, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rw [he, add_sub_cancel_left, inner_smul_right]

/-- The mean offset is bounded by the square root of the second-moment certificate
(`eq:mean-displacement-certificate` at a tested point). -/
theorem approxMom_offset_le_sqrt_target (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (cache x : E) (B : ℝ) (hB : approxMomTarget prior s v cache x ≤ B) :
    ‖approxMomOffset prior s v cache x‖ ≤ Real.sqrt B := by
  have h := (approxMomMatrix_certificates prior s v cache x).2.1.trans hB
  exact Real.le_sqrt_of_sq_le h

/-- Derived equal-time Jeffreys certificate: both second-moment certificates `|A|_F ≤ B` give
`J(ν_aux, ν_E) ≤ 4 |Δ| √B` for `1 ≤ v ≤ 2`. -/
theorem approxMom_equalTime_jeffreys_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (cache xE Δ : E) (B : ℝ)
    (hEuler : approxMomTarget prior s v cache xE ≤ B)
    (hAux : approxMomTarget prior s v cache (xE + Δ) ≤ B) :
    (jeffreysDiv (Channel.posterior prior (s + Real.log v) (xE + Δ))
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤ 4 * ‖Δ‖ * Real.sqrt B := by
  have hv : 0 < v := by linarith
  rw [approxMom_toReal_jeffreys_equalTime prior s v hv.ne']
  have hζE := approxMom_offset_le_sqrt_target prior s v cache xE B hEuler
  have hζA := approxMom_offset_le_sqrt_target prior s v cache (xE + Δ) B hAux
  have hnorm := norm_sub_le (approxMomOffset prior s v cache (xE + Δ))
    (approxMomOffset prior s v cache xE)
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm Δ
    (approxMomOffset prior s v cache (xE + Δ) - approxMomOffset prior s v cache xE))
  have hsize : ‖approxMomOffset prior s v cache (xE + Δ) - approxMomOffset prior s v cache xE‖ ≤
      2 * Real.sqrt B := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsize (norm_nonneg Δ)
  have hs0 : 0 ≤ ‖Δ‖ * (2 * Real.sqrt B) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left (hinner.trans hprod) hv.le
  have hcap := mul_le_mul_of_nonneg_right hvhi hs0
  nlinarith only [hscaled, hcap]

/-- The same certificate in terms of the acceptance of the two second-moment tests: the
soundness conclusion `|A|_F ≤ 11 κ L` (`approxMom_gaussian_guarantee`) at both points gives
`J ≤ 4 |Δ| √(11 κ L)`, the first inequality of `eq:approximate-derived-equal-time`. -/
theorem approxMom_equalTime_jeffreys_le_of_soundness (prior : Measure E)
    [IsProbabilityMeasure prior] (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (cache xE Δ : E)
    (κ L : ℝ)
    (hEuler : approxMomTarget prior s v cache xE ≤ 11 * (κ * L))
    (hAux : approxMomTarget prior s v cache (xE + Δ) ≤ 11 * (κ * L)) :
    (jeffreysDiv (Channel.posterior prior (s + Real.log v) (xE + Δ))
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤
      4 * ‖Δ‖ * Real.sqrt (11 * (κ * L)) :=
  approxMom_equalTime_jeffreys_le prior s v hvlo hvhi cache xE Δ _ hEuler hAux

end SqrtDiffusion.Tests
