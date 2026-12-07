import SqrtDiffusion.Diffusion.BrownianScalarCut

/-! # The finite-dimensional spatial path is a genuine product of scalar path laws -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Set

variable {ι : Type*} [Fintype ι]

abbrev VectorPath (a b : ℝ) (ι : Type*) [Fintype ι] := ForcingPath a b (EuclideanSpace ℝ ι)

def assemblePath {a b : ℝ} (w : ι → ScalarPath a b) : VectorPath a b ι :=
  ⟨fun t => toLp 2 (fun i => w i t),by
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi (fun i => (w i).continuous))⟩

def coordinatePath {a b : ℝ} (w : VectorPath a b ι) (i : ι) : ScalarPath a b :=
  ⟨fun t => w t i,(PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp w.continuous⟩

theorem assemblePath_apply {a b : ℝ} (w : ι → ScalarPath a b) (t : Icc a b) (i : ι) :
    assemblePath w t i = w i t := rfl

theorem coordinatePath_assemble {a b : ℝ} (w : ι → ScalarPath a b) :
    coordinatePath (assemblePath w) = w := rfl

theorem assemble_coordinatePath {a b : ℝ} (w : VectorPath a b ι) :
    assemblePath (coordinatePath w) = w := by ext t i; rfl

theorem measurable_assemblePath {a b : ℝ} :
    Measurable (assemblePath (ι := ι) (a := a) (b := b)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    (Measurable.of_eval (fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)))

theorem measurable_coordinatePath {a b : ℝ} :
    Measurable (coordinatePath (ι := ι) (a := a) (b := b)) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)

def vectorPathLaw {a b : ℝ} (hab : a ≤ b) (ι : Type*) [Fintype ι] : Measure (VectorPath a b ι) :=
  (Measure.pi (fun _ : ι => scalarPathLaw hab)).map assemblePath

instance {a b : ℝ} (hab : a ≤ b) : IsProbabilityMeasure (vectorPathLaw hab ι) :=
  (Measure.isProbabilityMeasure_map_iff measurable_assemblePath.aemeasurable).mpr inferInstance

theorem vectorPathLaw_coordinates {a b : ℝ} (hab : a ≤ b) :
    (vectorPathLaw hab ι).map coordinatePath = Measure.pi (fun _ : ι => scalarPathLaw hab) := by
  rw [vectorPathLaw,Measure.map_map measurable_coordinatePath measurable_assemblePath]
  exact Measure.map_id

theorem vectorPathLaw_initial {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ w ∂vectorPathLaw hab ι, w ⟨a,le_rfl,hab⟩ = 0 := by
  apply (ae_map_iff measurable_assemblePath.aemeasurable
    ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
  have h : ∀ i : ι, ∀ᵐ w ∂Measure.pi (fun _ : ι => scalarPathLaw hab), w i ⟨a,le_rfl,hab⟩ = 0 :=
    fun i => (measurePreserving_eval (fun _ : ι => scalarPathLaw hab) i).quasiMeasurePreserving.ae
      (scalarPathLaw_initial hab)
  filter_upwards [ae_all_iff.mpr h] with w hw
  ext i
  exact hw i

end SqrtDiffusion.Diffusion.Brownian
