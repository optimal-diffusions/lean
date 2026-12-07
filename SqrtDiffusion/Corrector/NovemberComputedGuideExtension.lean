import SqrtDiffusion.Corrector.NovemberComputedGuide
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Only values in the source time window enter the physical sampler. Extend
the actual November guide by a global AC primitive for the pre-existing
clock-transport API, without imposing smoothness across predictor knots. -/

open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

/-- Zero-extension of the time derivative of the computed guide. -/
def extendedGuideDerivative (η h : ℝ) (mean force : ℝ → E) : ℝ → E :=
  (Icc 0 h).indicator (fun u => force u-η • mean u)

def extendedGuidePrimitive (z : E) (D : ℝ → E) (t : ℝ) : E := z + ∫ u in 0..t,D u

/-- The compactly supported derivative is integrable; its primitive is
continuous everywhere, equals the computed guide at *every* source time,
and matches the forcing relation there, including both endpoints. -/
theorem computedGuide_globalPrimitive
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i,m.time i < m.time (i+1))
    (hweight : ∀ j,Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    {η h : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) :
    let mean := computedGuideMean m w z cache oracle N η
    let force := computedGuideForce m w z cache oracle N η
    let D := extendedGuideDerivative η h mean force
    let γ := extendedGuidePrimitive z D
    Integrable D ∧ Continuous γ ∧ γ 0 = z ∧
      (∀ t,γ t = γ 0 + ∫ u in 0..t,D u) ∧
      (∀ t ∈ Icc 0 h,γ t = mean t ∧ D t = force t-η • γ t) := by
  intro mean force D γ
  have hfund := computedGuide_fundamental m w z cache oracle hzero hstep hweight hN hη hη1
    hh le_rfl hhN
  have hion : IntegrableOn (fun u => force u-η • mean u) (Icc 0 h) := by
    rw [← uIcc_of_le hh]
    exact (intervalIntegrable_iff').mp hfund.1
  have hi : Integrable D := (integrable_indicator_iff measurableSet_Icc).mpr hion
  have h0 : γ 0 = z := by simp [γ,extendedGuidePrimitive]
  refine ⟨hi,continuous_const.add (hi.continuous_primitive (a := (0:ℝ))),h0,?_,?_⟩
  · intro t
    rw [h0]
    rfl
  · intro t ht
    have he : (∫ u in 0..t,D u) = ∫ u in 0..t,force u-η • mean u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      exact Set.indicator_of_mem (show u ∈ Icc 0 h from ⟨hu.1,hu.2.trans ht.2⟩) _
    have htF := computedGuide_fundamental m w z cache oracle hzero hstep hweight hN hη hη1
      ht.1 ht.2 hhN
    have hm : γ t = mean t := by
      change z + (∫ u in 0..t,D u) = _
      rw [he,htF.2]
      abel
    exact ⟨hm,by rw [hm]; exact Set.indicator_of_mem ht _⟩

end SqrtDiffusion.Corrector.November
