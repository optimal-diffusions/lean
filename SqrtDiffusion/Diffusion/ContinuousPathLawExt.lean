import SqrtDiffusion.Diffusion.ForcingPath
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective

/-! # Full Borel continuous-path laws are determined by finite evaluation tuples

This uses the evaluation-generated Borel sigma algebra. It does not assert that
the continuous functions form a measurable subset of an uncountable product.
-/
namespace SqrtDiffusion.Diffusion
open MeasureTheory MeasurableSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem continuousPath_measurableSpace_comap :
    (inferInstance : MeasurableSpace C(X,Y)) =
      MeasurableSpace.comap (fun w : C(X,Y) => (w : X → Y)) MeasurableSpace.pi := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi,comap_iSup,comap_comp,Function.comp_def]

theorem continuousPathLaw_ext {μ ν : Measure C(X,Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ I : Finset X,
      μ.map (fun w : C(X,Y) => I.restrict (w : X → Y)) =
      ν.map (fun w : C(X,Y) => I.restrict (w : X → Y))) : μ = ν := by
  have hf : Measurable (fun w : C(X,Y) => (w : X → Y)) :=
    Measurable.of_eval (fun x => ContinuousMap.measurable_eval x)
  have hp : μ.map (fun w : C(X,Y) => (w : X → Y)) =
      ν.map (fun w : C(X,Y) => (w : X → Y)) := by
    apply IsProjectiveLimit.unique (P := fun I => μ.map (fun w : C(X,Y) => I.restrict (w : X → Y)))
    · intro I
      rw [Measure.map_map (by fun_prop) hf]
      rfl
    · intro I
      rw [Measure.map_map (by fun_prop) hf]
      exact (h I).symm
  apply Measure.ext
  intro A hA
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun w : C(X,Y) => (w : X → Y)) MeasurableSpace.pi] A := by
    rw [← continuousPath_measurableSpace_comap]
    exact hA
  obtain ⟨B,hB,rfl⟩ := hA'
  rw [← Measure.map_apply hf hB,← Measure.map_apply hf hB,hp]

end SqrtDiffusion.Diffusion
