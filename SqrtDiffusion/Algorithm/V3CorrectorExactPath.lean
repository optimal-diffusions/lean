import SqrtDiffusion.Algorithm.V3CorrectorExactGrowth
import SqrtDiffusion.Algorithm.V3CorrectorExactShift
import SqrtDiffusion.Diffusion.ReverseSolutionPath

/-!
# Pathwise identification of the clipped corrector with the exact reverse diffusion

For the exact score and a label `ℓ`, the physical state `Z` of the clipped corrector satisfies
`Z_t = z + √(2η) B_t + ∫_0^t b` with the literal physical drift `b = physicalDrift`.  When the clipping is
inactive along the path (`‖(1+η)(m_{s+u}(Z_u) - M_u)‖ ≤ R` for all `u ∈ [0, h]`), the drift `b` is the
reverse drift `(1+η) m_{s+u}(Z_u) - η Z_u` (`reverseDrift`), so the time translate of `Z` is a solution of the
forced reverse equation (`IsForcedReversePath`) with forcing `√(2η)` times the translated noise, and by
the uniqueness theorem `reverseSolutionPath_eq_of_isSolution` it is the constructed exact reverse path.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hm' : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (R : ℝ) (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

omit [MeasurableSpace H] in
/-- When the clipping is inactive the physical drift is the reverse drift. -/
theorem physicalDrift_eq_reverseDrift (ω : H × VectorPath 0 (correctorClock eta h) ι)
    {u : ℝ} (hu : u ∈ Icc 0 h)
    (hclip : ‖(1 + eta) • (Channel.posteriorMean prior (s + u)
      (physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))‖ ≤ R) :
    physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω u =
      reverseDrift prior eta (s + u) (physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩) := by
  unfold physicalDrift reverseDrift
  rw [physicalStateReal_eq_of_mem hJ s h eta z m stored heta hh ω hu, normalizedField_exactVarianceScore,
    correctorClip_of_norm_le hclip]
  module

/-- The exact reverse diffusion of `Diffusion.reverseSolutionPath` on `[s, s+h]`, driven by the time
translate of a Brownian path on `[0, h]` and read in the elapsed time `τ = u - s`. -/
def exactPhysicalPath (hab : s ≤ s + h) (x : EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) :
    VectorPath 0 h ι :=
  unshiftPath s h (reverseSolutionPath prior hD hm' heta.le hab (x, shiftPath s h w))

theorem measurable_exactPhysicalPath (hab : s ≤ s + h) :
    Measurable (fun p : EuclideanSpace ℝ ι × VectorPath 0 h ι =>
      exactPhysicalPath s h eta prior hD hm' heta hab p.1 p.2) :=
  (measurable_unshiftPath s h).comp
    ((measurable_reverseSolutionPath prior hD hm' heta.le hab).comp
      (measurable_fst.prodMk ((measurable_shiftPath s h).comp measurable_snd)))

include heta hR in
/-- The physical state solves the forced reverse equation when the clipping is inactive and the noise starts
at zero. -/
theorem isForcedReversePath_physicalState (hab : s ≤ s + h)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))
    (ω : H × VectorPath 0 (correctorClock eta h) ι)
    (hB0 : physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore ω
      ⟨0, le_rfl, hh⟩ = 0)
    (hclip : ∀ u (hu : u ∈ Icc 0 h), ‖(1 + eta) • (Channel.posteriorMean prior (s + u)
      (physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))‖ ≤ R) :
    IsForcedReversePath prior eta hab (z ω.1)
      (Real.sqrt (2 * eta) • shiftPath s h
        (physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore ω))
      (shiftPath s h (physicalStatePath hJ s h eta z m stored heta hh ω)) := by
  intro t
  have ht0 : 0 ≤ t.1 - s := by linarith [t.2.1]
  have ht1 : t.1 - s ≤ h := by linarith [t.2.2]
  set τ : Icc 0 h := ⟨t.1 - s, ht0, ht1⟩ with hτ
  have hEq := physicalState_integralEquation hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR
    hz hm hp hscore ω τ
  have hz0 : (⟨s, le_rfl, hab⟩ : Icc s (s + h)) = ⟨s, le_rfl, hab⟩ := rfl
  have hinc : forcingIncrement hab (Real.sqrt (2 * eta) • shiftPath s h
      (physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore ω)) t =
      Real.sqrt (2 * eta) • physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR
        hz hm hp hscore ω τ := by
    rw [forcingIncrement_apply, forcingExtension_of_mem hab _ t.2,
      forcingExtension_of_mem hab _ ⟨le_rfl, hab⟩]
    change Real.sqrt (2 * eta) • shiftPath s h _ t - Real.sqrt (2 * eta) • shiftPath s h _ ⟨s, le_rfl, hab⟩ = _
    rw [shiftPath_apply, shiftPath_apply]
    have e0 : (⟨s - s, by linarith, by linarith⟩ : Icc 0 h) = ⟨0, le_rfl, hh⟩ :=
      Subtype.ext (sub_self s)
    rw [e0, hB0, smul_zero, sub_zero]
  have hint : ∫ r in s..(t : ℝ), forcedDriftIntegrand prior eta hab
      (shiftPath s h (physicalStatePath hJ s h eta z m stored heta hh ω)) r =
      ∫ r in (0 : ℝ)..(τ : ℝ), physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω r := by
    have e1 : (∫ r in s..(t : ℝ), forcedDriftIntegrand prior eta hab
        (shiftPath s h (physicalStatePath hJ s h eta z m stored heta hh ω)) r) =
        ∫ r in (0 : ℝ)..(τ : ℝ), forcedDriftIntegrand prior eta hab
          (shiftPath s h (physicalStatePath hJ s h eta z m stored heta hh ω)) (s + r) := by
      rw [intervalIntegral.integral_comp_add_left (fun r => forcedDriftIntegrand prior eta hab
        (shiftPath s h (physicalStatePath hJ s h eta z m stored heta hh ω)) r) s]
      have : s + (τ : ℝ) = t := by simp [hτ]
      rw [this, add_zero]
    rw [e1]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le τ.2.1] at hr
    have hrh : r ∈ Icc 0 h := ⟨hr.1, hr.2.trans τ.2.2⟩
    have hsr : s + r ∈ Icc s (s + h) := ⟨by linarith [hr.1], by linarith [hrh.2]⟩
    simp only [forcedDriftIntegrand]
    rw [forcingExtension_of_mem hab _ hsr,
      physicalDrift_eq_reverseDrift hJ s h eta z m stored prior R heta hh ω hrh (hclip r hrh)]
    congr 2
    rw [shiftPath_apply]
    change physicalState hJ s h eta z m stored heta hh ω _ = _
    congr 1
    exact Subtype.ext (by simp)
  rw [hint, hinc]
  change physicalState hJ s h eta z m stored heta hh ω τ = _
  rw [hEq]


end SqrtDiffusion.Algorithm.Execution.CorrectorV3
