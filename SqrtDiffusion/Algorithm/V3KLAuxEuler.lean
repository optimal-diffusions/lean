import SqrtDiffusion.Algorithm.V3CorrectorExactLimit

/-!
# The exact-score corrector chain without the hypothesis `η ≠ 1`

The chain `physicalState_integralEquation`, `norm_physicalState_le`,
`isForcedReversePath_physicalState`, `totalVariation_clipped_exact_le`,
`tendsto_tv_exactBaselineLaw` used to carry the hypothesis `η ≠ 1`, through the guide equation
`retardedGuide_integralEquation` of the *retarded* guide, which needed the almost-everywhere
continuity of `retardedMean`.

After the retarget onto the unlagged guiding trajectory `correctorGuide`
(`eq:guiding-trajectory`), the guide equation is `correctorGuide_integralEquation_of_nonneg`, which
holds for every `0 < η` with no restriction, so the whole chain is already available at every
strength.  The `_any` names are kept as aliases for the strength-one auxiliary sampler.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set Predictor Filter ProbabilityTheory ScoreProgram
open scoped Topology ENNReal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

section Growth
universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (R : ℝ)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))

include hD hmom hscore hz hm hp in
/-- `norm_physicalState_le` for every strength. -/
theorem norm_physicalState_le_any (ω : H × VectorPath 0 (correctorClock eta h) ι) (AM : ℝ)
    (hAM : ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + τ)‖ ≤ AM)
    (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R) (t : Icc 0 h) :
    ‖physicalState hJ s h eta z m stored heta hh ω t‖ ≤
      growthBound h eta AM (signalGrowthRadius (s + h) D)
        (‖z ω.1‖ + Real.sqrt (2 * eta) *
          ‖physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
            hscore ω‖) :=
  norm_physicalState_le hJ s h eta z m stored prior hD hmom R hz hm hp hscore ω AM hAM heta hh hR t

end Growth

section Laws
universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))

include hD hmom hz hm hp hscore hR in
/-- **Pathwise identification on the good event.**  If the physical noise starts at `0` and the exit
function of `(label, physical noise)` does not exceed the clipping radius, the physical state path of
the exact clipped corrector is the exact reverse path driven by the physical noise. -/
theorem physicalStatePath_eq_exactPhysicalPath (hab : s ≤ s + h) (AM : ℝ)
    (ω : H × VectorPath 0 (correctorClock eta h) ι)
    (hAM : ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + τ)‖ ≤ AM)
    (hB0 : physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
      hscore ω ⟨0, le_rfl, hh⟩ = 0)
    (hgood : exitFunction h eta z AM (signalGrowthRadius (s + h) D)
      (ω.1, physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
        hscore ω) ≤ R) :
    physicalStatePath hJ s h eta z m stored heta hh ω =
      exactPhysicalPath s h eta prior hD hmom heta hab (z ω.1)
        (physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
          hscore ω) := by
  set B := physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
    hscore with hB
  have hnorm := fun u (hu : u ∈ Icc 0 h) => norm_physicalState_le hJ s h eta z m stored prior hD hmom
    R hz hm hp hscore ω AM hAM heta hh hR ⟨u, hu⟩
  have hclip : ∀ u (hu : u ∈ Icc 0 h), ‖(1 + eta) • (Channel.posteriorMean prior (s + u)
      (physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))‖ ≤ R := by
    intro u hu
    refine (norm_remaining_exact_le s h eta prior hD hmom heta _ hu.2 _).trans ?_
    have h1 := hnorm u hu
    have h2 := hAM u hu
    refine le_trans ?_ hgood
    unfold exitFunction clipThreshold
    have hη : 0 ≤ 1 + eta := by linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hη
  have hsol := isForcedReversePath_physicalState hJ s h eta z m stored prior R heta hh hR hab
    hz hm hp hscore ω hB0 hclip
  have := reverseSolutionPath_eq_of_isSolution prior hD hmom heta.le hab
    (p := (z ω.1, shiftPath s h (B ω))) hsol
  simp only [exactPhysicalPath]
  rw [this, unshiftPath_shiftPath]

include hD hmom hz hm hp hscore hR in
/-- `tendsto_tv_exactBaselineLaw` for every strength (in particular `η = 1`). -/
theorem tendsto_tv_exactBaselineLaw_any (hab : s ≤ s + h) (AM : ℝ)
    (hAM : ∀ ℓ, ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + τ)‖ ≤ AM)
    (μ : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ)]
    [IsProbabilityMeasure (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ)] :
    Tendsto (fun n : ℕ => SqrtDiffusion.totalVariationDistance
      (auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh
        (add_nonneg hR (Nat.cast_nonneg n)) hz hm hp hscore μ)
      (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ)) atTop (𝓝 0) :=
  tendsto_tv_exactBaselineLaw hJ s h eta R z m stored prior hD hmom heta hh hR hz hm hp hscore
    hab AM hAM μ

end Laws

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
