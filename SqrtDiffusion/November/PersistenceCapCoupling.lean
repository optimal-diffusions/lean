import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Lift a pathwise-uniform cap to an arbitrary common realization of the path
and a randomized estimate. All exceptional sets are measured by outer measure. -/
theorem persistence_cap_coupling {X Ω S : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure X} {R : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {path : Ω → X} (law : MeasurePreserving path R P) (good : X → S → Prop)
    (over : S → Prop) (fallback : S) (safe : ∀ x, good x fallback)
    {ε : ℝ} (cap : ∀ f : X → S, (∀ x, good x (f x)) → P.real {x | over (f x)} ≤ ε)
    (est : Ω → S) (bad : Set Ω) (upper : ∀ ω ∉ bad, good (path ω) (est ω)) :
    R.real {ω | over (est ω)} ≤ R.real bad + ε := by
  classical
  let event := {ω | over (est ω)} \ bad
  let witness (x : X) := if h : ∃ ω ∈ event, path ω = x then est h.choose else fallback
  have valid x : good x (witness x) := by
    unfold witness
    split
    next h => exact (congrArg (fun z => good z (est h.choose)) h.choose_spec.2).mp (upper _ h.choose_spec.1.2)
    next => exact safe x
  have incl : path '' event ⊆ {x | over (witness x)} := by
    rintro _ ⟨ω, hω, rfl⟩
    have h : ∃ v ∈ event, path v = path ω := ⟨ω, hω, rfl⟩
    change over (witness (path ω))
    simp only [witness, dite_eq_left h]
    exact h.choose_spec.1.1
  have sub := Measure.le_map_apply_image (μ := R) law.measurable.aemeasurable event
  rw [law.map_eq] at sub
  have bound : R.real event ≤ ε :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (sub.trans (measure_mono incl))).trans (cap witness valid)
  have cover : {ω | over (est ω)} ⊆ bad ∪ event := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inl hb
    · exact Or.inr ⟨hω,hb⟩
  exact (measureReal_mono cover).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bound))

end SqrtDiffusion.November
