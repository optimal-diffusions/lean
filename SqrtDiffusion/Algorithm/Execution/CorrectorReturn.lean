import SqrtDiffusion.Algorithm.Execution.CorrectorGuide

/-! # Pure transformed state and invertible endpoint return

Pushforwards below apply to any supplied measure. No measure is asserted to be
a simulator output, a clipped diffusion law, or a target distribution.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

def correctorQueryTime (s eta sigma : ℝ) : ℝ := s + correctorInverseClock eta sigma

def correctorQueryPoint (sigma : ℝ) (x : E) : E :=
  correctorGuide hJ s h eta z m stored (correctorQueryTime s eta sigma) +
    Real.exp (-eta * correctorInverseClock eta sigma) • x

def correctorReturn (x : E) : E :=
  correctorGuide hJ s h eta z m stored (s + h) + Real.exp (-eta * h) • x

def correctorReturnInverse (y : E) : E :=
  (Real.exp (-eta * h))⁻¹ • (y - correctorGuide hJ s h eta z m stored (s + h))

theorem continuous_correctorReturn : Continuous (correctorReturn hJ s h eta z m stored) := by
  unfold correctorReturn
  fun_prop

theorem continuous_correctorReturnInverse : Continuous (correctorReturnInverse hJ s h eta z m stored) := by
  unfold correctorReturnInverse
  fun_prop

@[simp] theorem correctorReturnInverse_return (x : E) :
    correctorReturnInverse hJ s h eta z m stored (correctorReturn hJ s h eta z m stored x) = x := by
  simp [correctorReturn, correctorReturnInverse, smul_smul, Real.exp_ne_zero]

@[simp] theorem correctorReturn_returnInverse (y : E) :
    correctorReturn hJ s h eta z m stored (correctorReturnInverse hJ s h eta z m stored y) = y := by
  simp [correctorReturn, correctorReturnInverse, smul_smul, Real.exp_ne_zero]

theorem correctorReturnInverse_exp (y : E) :
    correctorReturnInverse hJ s h eta z m stored y =
      Real.exp (eta * h) • (y - correctorGuide hJ s h eta z m stored (s + h)) := by
  rw [correctorReturnInverse, ← Real.exp_neg]
  congr 2
  ring

def correctorReturnMeasurableEquiv : E ≃ᵐ E where
  toFun := correctorReturn hJ s h eta z m stored
  invFun := correctorReturnInverse hJ s h eta z m stored
  left_inv := correctorReturnInverse_return hJ s h eta z m stored
  right_inv := correctorReturn_returnInverse hJ s h eta z m stored
  measurable_toFun := (continuous_correctorReturn hJ s h eta z m stored).measurable
  measurable_invFun := (continuous_correctorReturnInverse hJ s h eta z m stored).measurable

theorem correctorQueryPoint_final (heta : 0 < eta) (x : E) :
    correctorQueryPoint hJ s h eta z m stored (correctorClock eta h) x =
      correctorReturn hJ s h eta z m stored x := by
  simp only [correctorQueryPoint, correctorQueryTime, correctorInverseClock_clock heta, correctorReturn]

def correctorReturnLaw (mu : Measure E) : Measure E :=
  mu.map (correctorReturn hJ s h eta z m stored)

theorem correctorReturnLaw_apply (mu : Measure E) {A : Set E} (hA : MeasurableSet A) :
    correctorReturnLaw hJ s h eta z m stored mu A =
      mu ((correctorReturn hJ s h eta z m stored) ⁻¹' A) :=
  Measure.map_apply (continuous_correctorReturn hJ s h eta z m stored).measurable hA

theorem correctorReturnLaw_mass (mu : Measure E) :
    correctorReturnLaw hJ s h eta z m stored mu univ = mu univ := by
  rw [correctorReturnLaw_apply hJ s h eta z m stored mu MeasurableSet.univ, preimage_univ]

instance correctorReturnLaw_finite (mu : Measure E) [IsFiniteMeasure mu] :
    IsFiniteMeasure (correctorReturnLaw hJ s h eta z m stored mu) := mu.isFiniteMeasure_map _

instance correctorReturnLaw_probability (mu : Measure E) [IsProbabilityMeasure mu] :
    IsProbabilityMeasure (correctorReturnLaw hJ s h eta z m stored mu) := by
  constructor
  rw [correctorReturnLaw_mass, measure_univ]

theorem correctorReturnLaw_undo (mu : Measure E) :
    (correctorReturnLaw hJ s h eta z m stored mu).map
      (correctorReturnInverse hJ s h eta z m stored) = mu := by
  rw [correctorReturnLaw, Measure.map_map
    (continuous_correctorReturnInverse hJ s h eta z m stored).measurable
    (continuous_correctorReturn hJ s h eta z m stored).measurable]
  have he : correctorReturnInverse hJ s h eta z m stored ∘ correctorReturn hJ s h eta z m stored = id := by
    funext x
    exact correctorReturnInverse_return hJ s h eta z m stored x
  rw [he, Measure.map_id]

variable {α : Type v} [MeasurableSpace α]

theorem measurable_correctorQueryPoint {z m x : α → E} {stored : α → CorrectorStored J ι} {sigma : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hx : Measurable x) (hp : Measurable stored) (hs : Measurable sigma) :
    Measurable (fun p => correctorQueryPoint hJ s h eta (z p) (m p) (stored p) (sigma p) (x p)) := by
  have ht := (measurable_correctorInverseClock eta).comp hs
  exact (measurable_correctorGuide hJ s h eta hz hm hp (measurable_const.add ht)).add
    ((ht.const_mul (-eta)).exp.smul hx)

theorem measurable_correctorReturn_joint {z m x : α → E} {stored : α → CorrectorStored J ι}
    (hz : Measurable z) (hm : Measurable m) (hx : Measurable x) (hp : Measurable stored) :
    Measurable (fun p => correctorReturn hJ s h eta (z p) (m p) (stored p) (x p)) :=
  (measurable_correctorGuide hJ s h eta hz hm hp measurable_const).add (hx.const_smul (Real.exp (-eta * h)))

end SqrtDiffusion.Algorithm.Execution
