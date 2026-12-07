import Mathlib.Probability.Independence.Basic

/-! # A finite product coordinate is fresh for a full coordinate-invariant continuation

The entire complementary tuple is independent, not merely pairs of coordinates.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set
universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]
variable {X : Type v} [MeasurableSpace X] {Y : Type w} [MeasurableSpace Y]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Independence from an arbitrary measurable function of all other coordinates. -/
theorem finiteSeed_coordinate_independent (a : I) (x0 : X) (f : (I → X) → Y) (hf : Measurable f)
    (hignore : ∀ s t : I → X, (∀ i, i ≠ a → s i = t i) → f s = f t) :
    IndepFun (fun t : I → X => t a) f (Measure.pi fun _ : I => μ) := by
  let rest : Finset I := Finset.univ.erase a
  let fill (q : rest → X) (i : I) : X :=
    if h : i = a then x0 else q ⟨i, by simp [rest, h]⟩
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = a
    · simpa only [fill, dite_eq_left hi] using (measurable_const : Measurable (fun _ : rest → X => x0))
    · simpa only [fill, dite_eq_right hi] using (measurable_pi_apply (⟨i, by simp [rest, hi]⟩ : rest))
  have hall : iIndepFun (fun i (t : I → X) => t i) (Measure.pi fun _ : I => μ) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hd : Disjoint ({a} : Finset I) rest := by simp [rest]
  have hi := hall.indepFun_finset {a} rest hd (fun i => measurable_pi_apply i)
  have hj := hi.comp (measurable_pi_apply (⟨a, by simp⟩ : ({a} : Finset I))) (hf.comp hm)
  have he (t : I → X) : f (fill (fun i : rest => t i)) = f t := by
    apply hignore
    intro i hia
    simp only [fill, dite_eq_right hia]
  simpa only [Function.comp_def, he] using hj

/-- Exact joint law with the complete continuation; no selected-coordinate marginal shortcut. -/
theorem finiteSeed_coordinate_joint (a : I) (x0 : X) (f : (I → X) → Y) (hf : Measurable f)
    (hignore : ∀ s t : I → X, (∀ i, i ≠ a → s i = t i) → f s = f t) :
    (Measure.pi fun _ : I => μ).map (fun t => (t a, f t)) =
      μ.prod ((Measure.pi fun _ : I => μ).map f) := by
  have hi := finiteSeed_coordinate_independent μ a x0 f hf hignore
  have hj := hi.map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable hf.aemeasurable
  rw [(measurePreserving_eval (fun _ : I => μ) a).map_eq] at hj
  exact hj

end SqrtDiffusion.Algorithm.Execution
