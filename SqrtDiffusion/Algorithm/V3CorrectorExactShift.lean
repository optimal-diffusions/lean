import SqrtDiffusion.Diffusion.ReverseSolutionPath
import SqrtDiffusion.Diffusion.BrownianTimeScaling

/-!
# Time translation of Brownian paths

The reverse diffusion of `Diffusion.reverseSolutionPath` on `[s, s+h]` is driven by the Wiener law on
`VectorPath s (s+h)`, while the corrector uses the physical noise on `VectorPath 0 h` (elapsed time `τ`).
The translation `w ↦ (u ↦ w(u - s))` preserves the Wiener law: both laws are the time-scaled unit
Brownian path, `timeScaledPath` has the same formula in both coordinates.
-/

noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι]

/-- The time translation of a path on `[0, h]` to `[s, s+h]`. -/
def shiftScalar (s h : ℝ) (w : ScalarPath 0 h) : ScalarPath s (s + h) :=
  ⟨fun t => w ⟨t.1 - s, by linarith [t.2.1], by linarith [t.2.2]⟩, by
    exact w.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩

theorem measurable_shiftScalar (s h : ℝ) : Measurable (shiftScalar s h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

theorem shiftScalar_timeScaledPath (s h : ℝ) (hh : 0 ≤ h) (w : UnitPath) :
    shiftScalar s h (timeScaledPath hh w) =
      timeScaledPath (le_add_of_nonneg_right hh : s ≤ s + h) w := by
  ext t
  simp only [shiftScalar, timeScaledPath_apply, ContinuousMap.coe_mk]
  have e1 : (s + h - s) = h - 0 := by ring
  rw [e1]
  congr 2
  apply Subtype.ext
  simp [normalizeTime]

theorem scalarPathLaw_map_shift (s h : ℝ) (hh : 0 ≤ h) :
    (scalarPathLaw hh).map (shiftScalar s h) =
      scalarPathLaw (le_add_of_nonneg_right hh : s ≤ s + h) := by
  rw [scalarPathLaw, scalarPathLaw, Measure.map_map (measurable_shiftScalar s h)
    (measurable_timeScaledPath hh)]
  congr 1
  funext w
  exact shiftScalar_timeScaledPath s h hh w

/-- The time translation of a vector path on `[0, h]` to `[s, s+h]`. -/
def shiftPath (s h : ℝ) (w : VectorPath 0 h ι) : VectorPath s (s + h) ι :=
  ⟨fun t => w ⟨t.1 - s, by linarith [t.2.1], by linarith [t.2.2]⟩, by
    exact w.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩

/-- The inverse time translation of a vector path on `[s, s+h]` to `[0, h]`. -/
def unshiftPath (s h : ℝ) (v : VectorPath s (s + h) ι) : VectorPath 0 h ι :=
  ⟨fun τ => v ⟨s + τ.1, by linarith [τ.2.1], by linarith [τ.2.2]⟩, by
    exact v.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩

theorem measurable_shiftPath (s h : ℝ) : Measurable (shiftPath (ι := ι) s h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

theorem measurable_unshiftPath (s h : ℝ) : Measurable (unshiftPath (ι := ι) s h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

theorem unshiftPath_shiftPath (s h : ℝ) (w : VectorPath 0 h ι) :
    unshiftPath s h (shiftPath s h w) = w := by
  ext τ i
  simp [unshiftPath, shiftPath]

theorem shiftPath_unshiftPath (s h : ℝ) (v : VectorPath s (s + h) ι) :
    shiftPath s h (unshiftPath s h v) = v := by
  ext t i
  simp [unshiftPath, shiftPath]

theorem unshiftPath_apply (s h : ℝ) (v : VectorPath s (s + h) ι) (τ : Icc 0 h) :
    unshiftPath s h v τ = v ⟨s + τ.1, by linarith [τ.2.1], by linarith [τ.2.2]⟩ := rfl

theorem shiftPath_apply (s h : ℝ) (w : VectorPath 0 h ι) (t : Icc s (s + h)) :
    shiftPath s h w t = w ⟨t.1 - s, by linarith [t.2.1], by linarith [t.2.2]⟩ := rfl

theorem shiftPath_comp_assemble (s h : ℝ) :
    shiftPath (ι := ι) s h ∘ assemblePath =
      assemblePath ∘ (fun (w : ι → ScalarPath 0 h) i => shiftScalar s h (w i)) := by
  funext w
  ext t i
  rfl

/-- The time translation preserves the Wiener law. -/
theorem vectorPathLaw_map_shift (s h : ℝ) (hh : 0 ≤ h) :
    (vectorPathLaw hh ι).map (shiftPath s h) =
      vectorPathLaw (le_add_of_nonneg_right hh : s ≤ s + h) ι := by
  rw [vectorPathLaw, vectorPathLaw, Measure.map_map (measurable_shiftPath s h) measurable_assemblePath,
    shiftPath_comp_assemble, ← Measure.map_map measurable_assemblePath]
  · congr 1
    rw [Measure.pi_map_pi (fun _ => (measurable_shiftScalar s h).aemeasurable)]
    simp only [scalarPathLaw_map_shift]
  · exact Measurable.of_eval (fun i => (measurable_shiftScalar s h).comp (measurable_pi_apply i))

end SqrtDiffusion.Diffusion.Brownian
