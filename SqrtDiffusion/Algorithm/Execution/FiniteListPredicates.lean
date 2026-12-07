import SqrtDiffusion.Algorithm.Execution.FiniteListOperations

/-! # Measurable predicates on actual finite recorded histories -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v
variable {X : Type u} [MeasurableSpace X]
variable {α : Type v} [MeasurableSpace α]

theorem measurable_exists_mem_finiteList (x0 : X) (P : α → X → Prop)
    (hP : Measurable (Function.uncurry P)) {xs : α → List X} (hxs : Measurable xs) :
    Measurable (fun a => ∃ x ∈ xs a, P a x) := by
  have he (a : α) : (∃ x ∈ xs a, P a x) ↔
      ∃ k : ℕ, k < (xs a).length ∧ P a ((xs a)[k]?.getD x0) := by
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hx
      refine ⟨k, hk, ?_⟩
      simpa only [List.getElem?_eq_getElem hk, Option.getD_some, heq] using hp
    · rintro ⟨k, hk, hp⟩
      refine ⟨(xs a)[k], List.getElem_mem hk, ?_⟩
      simpa only [List.getElem?_eq_getElem hk, Option.getD_some] using hp
  have hm : Measurable (fun a => ∃ k : ℕ, k < (xs a).length ∧ P a ((xs a)[k]?.getD x0)) :=
    Measurable.exists fun k =>
      (measurable_const.lt (measurable_finiteList_length.comp hxs)).and
        (hP.comp (measurable_id.prodMk ((measurable_finiteList_getD k x0).comp hxs)))
  simpa only [he] using hm

end SqrtDiffusion.Algorithm.Execution
