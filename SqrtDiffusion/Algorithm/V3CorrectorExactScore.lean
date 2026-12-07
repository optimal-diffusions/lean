import SqrtDiffusion.Algorithm.V3CorrectorExactLimit

/-!
# The score error integral in physical time

The score error integral `F(ω) = ∫_0^{clock h} |D₁ - D₂|² dσ` of `V3CorrectorScoreError` is expressed in the
elapsed physical time `τ`, along the physical state `Z`:
`F(ω) = ∫_0^h |clip_R((1+η)(m̂¹_{s+τ}(Z_τ) - M_τ)) - clip_R((1+η)(m̂²_{s+τ}(Z_τ) - M_τ))|² dτ`
(`scoreErrorIntegral_eq_physical`), by the change of variables `σ = clock τ`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open scoped Topology
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)

include heta in
/-- The physical coordinates of the baseline coordinates of `(ℓ, Zp)` are `(ℓ, Zp)`. -/
theorem physicalCoordinates_physicalToBaseline (p : H × VectorPath 0 h ι) :
    physicalCoordinates hJ s h eta z m stored heta hh
      (physicalToBaseline hJ s h eta z m stored heta hh p) = p := by
  refine Prod.ext rfl ?_
  apply ContinuousMap.ext
  intro t
  have hin : clockInverseNode h eta hh (physicalClockNode heta hh (t : ℝ)) = t := by
    apply Subtype.ext
    have h1 := clockInverseNode_val h eta heta hh (physicalClockNode heta hh (t : ℝ))
    rw [h1]
    have h2 : ((physicalClockNode heta hh (t : ℝ) : Icc 0 (correctorClock eta h)) : ℝ) =
        correctorClock eta (t : ℝ) := by
      simp only [physicalClockNode, projIcc_of_mem hh t.2]
    rw [h2, correctorInverseClock_clock heta]
  change physicalState hJ s h eta z m stored heta hh
      (physicalToBaseline hJ s h eta z m stored heta hh p) t = p.2 t
  unfold physicalState physicalToBaseline baselinePath
  simp only [correctorBrownianBaseline, brownianValue, ContinuousMap.coe_mk]
  rw [hin]
  have hs : Real.sqrt (2 * eta) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have e1 : Real.exp (-eta * (t : ℝ)) • (Real.sqrt (2 * eta) • ((Real.sqrt (2 * eta))⁻¹ •
      (Real.exp (eta * (t : ℝ)) • (p.2 t - correctorGuide hJ s h eta (z p.1) (m p.1) (stored p.1) (s + (t : ℝ)))))) =
      p.2 t - correctorGuide hJ s h eta (z p.1) (m p.1) (stored p.1) (s + (t : ℝ)) := by
    have hex : Real.exp (-eta * (t : ℝ)) * Real.exp (eta * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsc : Real.exp (-eta * (t : ℝ)) * (Real.sqrt (2 * eta) * ((Real.sqrt (2 * eta))⁻¹ *
        Real.exp (eta * (t : ℝ)))) = 1 := by
      calc _ = (Real.sqrt (2 * eta) * (Real.sqrt (2 * eta))⁻¹) *
          (Real.exp (-eta * (t : ℝ)) * Real.exp (eta * (t : ℝ))) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hs, hex, one_mul]
    calc _ = (Real.exp (-eta * (t : ℝ)) * (Real.sqrt (2 * eta) * ((Real.sqrt (2 * eta))⁻¹ *
        Real.exp (eta * (t : ℝ))))) • (p.2 t - correctorGuide hJ s h eta (z p.1) (m p.1) (stored p.1) (s + (t : ℝ))) := by
          simp only [smul_smul]
      _ = _ := by rw [hsc, one_smul]
  have e2 : (p.1, p.2) = p := rfl
  rw [e1]
  abel


include heta hR hh in
/-- The normalized clipped drift along the baseline coordinate, in the physical time `τ` of the clock time
`σ`, evaluated at the physical state. -/
theorem intervalZero_baselineDrift_eq
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω : H × VectorPath 0 (correctorClock eta h) ι) (σ : Icc 0 (correctorClock eta h)) :
    intervalZero (baselineDrift hJ s h eta R z m stored score) σ ω =
      Real.exp (-eta * (clockInverseNode h eta hh σ : ℝ)) •
        correctorClip R ((1 + eta) • (Oracle.normalizedField score (s + (clockInverseNode h eta hh σ : ℝ))
          (physicalState hJ s h eta z m stored heta hh ω (clockInverseNode h eta hh σ)) -
            correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + (clockInverseNode h eta hh σ : ℝ)))) := by
  set t := clockInverseNode h eta hh σ with ht
  have hw := weighted_clockPulledBaselineDrift hJ s h eta R z m stored score heta hh ω t
  have hclock : correctorClock eta (t : ℝ) = σ.1 := by
    rw [ht, clockInverseNode_val h eta heta hh σ, correctorClock_inverseClock heta σ.2.1]
  unfold clockPulledBaselineDrift at hw
  rw [hclock, intervalZero_of_mem _ σ] at hw
  rw [intervalZero_of_mem _ σ, ← hw, smul_smul, smul_smul]
  have hc : Real.exp (-eta * (t : ℝ)) * Real.exp (-eta * (t : ℝ)) * Real.exp (2 * eta * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    rw [show -eta * (t : ℝ) + -eta * (t : ℝ) + 2 * eta * (t : ℝ) = 0 by ring]
    exact Real.exp_zero
  rw [hc, one_smul]


/-- The score error integrand in physical time: the difference of the clipped drifts of two score fields,
along a physical path `Zp` of the label `ℓ`. -/
def physicalScoreError (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ℓ : H) (Zp : VectorPath 0 h ι) : ℝ :=
  ∫ u in (0 : ℝ)..h,
    ‖correctorClip R ((1 + eta) • (Oracle.normalizedField score₁ (s + u) (Zp (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))) -
      correctorClip R ((1 + eta) • (Oracle.normalizedField score₂ (s + u) (Zp (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))‖ ^ 2

include heta hR in
/-- **The score error integral in physical time**: `F(ω) = ∫_0^h |clip(..m̂¹..) - clip(..m̂²..)|² dτ` along the
physical state. -/
theorem scoreErrorIntegral_eq_physical
    (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ ω =
      physicalScoreError hJ s h eta R z m stored hh score₁ score₂ ω.1
        (physicalStatePath hJ s h eta z m stored heta hh ω) := by
  set Gt : ℝ → ℝ := fun u =>
    ‖correctorClip R ((1 + eta) • (Oracle.normalizedField score₁ (s + u)
        (physicalState hJ s h eta z m stored heta hh ω (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))) -
      correctorClip R ((1 + eta) • (Oracle.normalizedField score₂ (s + u)
        (physicalState hJ s h eta z m stored heta hh ω (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)))‖ ^ 2 with hGt
  set f : ℝ → ℝ := fun v => Real.exp (-2 * eta * correctorInverseClock eta v) *
    Gt (correctorInverseClock eta v) with hf
  have hpt : ∀ σ ∈ Icc 0 (correctorClock eta h),
      ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
        intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2 = f σ := by
    intro σ hσ
    have h1 := intervalZero_baselineDrift_eq hJ s h eta R z m stored heta hh hR score₁ ω ⟨σ, hσ⟩
    have h2 := intervalZero_baselineDrift_eq hJ s h eta R z m stored heta hh hR score₂ ω ⟨σ, hσ⟩
    have hv := clockInverseNode_val h eta heta hh ⟨σ, hσ⟩
    simp only at hv
    rw [h1, h2, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hf]
    simp only
    have hnode : projIcc 0 h hh (correctorInverseClock eta σ) = clockInverseNode h eta hh ⟨σ, hσ⟩ := rfl
    have e : Real.exp (-eta * (clockInverseNode h eta hh ⟨σ, hσ⟩ : ℝ)) ^ 2 =
        Real.exp (-2 * eta * correctorInverseClock eta σ) := by
      rw [← Real.exp_nat_mul, ← hv]
      congr 1
      push_cast
      ring
    rw [e, hGt]
    simp only
    rw [hnode, ← hv]
  have hlhs : scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ ω =
      ∫ σ in Icc 0 (correctorClock eta h), f σ := by
    unfold scoreErrorIntegral
    exact setIntegral_congr_fun measurableSet_Icc hpt
  rw [hlhs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (correctorClock_nonneg heta hh),
    ← correctorClock_integral_substitution eta heta h f]
  unfold physicalScoreError
  apply intervalIntegral.integral_congr
  intro u _
  simp only [smul_eq_mul, hf, correctorInverseClock_clock heta]
  have : Real.exp (2 * eta * u) * Real.exp (-2 * eta * u) = 1 := by
    rw [← Real.exp_add]; simp
  show _ = Gt u
  rw [← mul_assoc, this, one_mul]

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
