import SqrtDiffusion.Diffusion.ContinuousPathLawExt
import Mathlib.Probability.Independence.Basic

/-! # Independence of full Borel paths from their entire evaluation processes -/
namespace SqrtDiffusion.Diffusion
open MeasureTheory MeasurableSpace ProbabilityTheory

variable {X Y Z V Ω : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace V]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [SecondCountableTopology Z] [SecondCountableTopology V]
  [LocallyCompactSpace X] [LocallyCompactSpace Z] [RegularSpace Y] [RegularSpace V]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Ω]

theorem continuousPath_measurableSet_preimage {A : Set C(X,Y)} (hA : MeasurableSet A) :
    ∃ B : Set (X → Y), MeasurableSet B ∧
      (fun w : C(X,Y) => (w : X → Y)) ⁻¹' B = A := by
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun w : C(X,Y) => (w : X → Y)) MeasurableSpace.pi] A := by
    rw [← continuousPath_measurableSpace_comap]
    exact hA
  exact hA'

theorem indepFun_continuousPaths {μ : Measure Ω} {f : Ω → C(X,Y)} {g : Ω → C(Z,V)}
    (h : IndepFun (fun ω => (f ω : X → Y)) (fun ω => (g ω : Z → V)) μ) :
    IndepFun f g μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  obtain ⟨A',hA',rfl⟩ := continuousPath_measurableSet_preimage hA
  obtain ⟨B',hB',rfl⟩ := continuousPath_measurableSet_preimage hB
  exact h.measure_inter_preimage_eq_mul A' B' hA' hB'

end SqrtDiffusion.Diffusion
