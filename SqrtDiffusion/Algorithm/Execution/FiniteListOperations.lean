import SqrtDiffusion.Algorithm.Execution.FiniteListMeasurable

/-! # Measurable finite-list operations with the genuine coproduct sigma-algebra -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v w
variable {X : Type u} [MeasurableSpace X]
variable {Y : Type v} [MeasurableSpace Y]
variable {α : Type w} [MeasurableSpace α]

theorem measurable_finiteList_map (f : X → Y) (hf : Measurable f) :
    Measurable (List.map f) := by
  apply measurable_from_finiteList
  intro n
  simp only [List.map_ofFn]
  exact (measurable_finiteList_ofFn n).comp
    (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i))

theorem measurable_finiteList_tuple_append {n : ℕ} {values : α → Fin n → X}
    {tail : α → List X} (hv : Measurable values) (ht : Measurable tail) :
    Measurable (fun a => List.ofFn (values a) ++ tail a) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    simp only [List.ofFn_succ, List.cons_append]
    apply measurable_finiteList_cons ((measurable_pi_apply 0).comp hv)
    exact ih (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hv)

theorem measurable_finiteList_append {xs ys : α → List X}
    (hx : Measurable xs) (hy : Measurable ys) : Measurable (fun a => xs a ++ ys a) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have he (a : α) : xs a = [] := by
      cases xs a with
      | nil => rfl
      | cons x _ => exact isEmptyElim x
    simpa only [he, List.nil_append] using hy
  let x0 : X := Classical.choice hX
  let f (n : ℕ) (a : α) := (List.ofFn fun i : Fin n => (xs a)[i.val]?.getD x0) ++ ys a
  have hm (n : ℕ) : Measurable (f n) :=
    measurable_finiteList_tuple_append
      (Measurable.of_eval fun i => (measurable_finiteList_getD i.val x0).comp hx) hy
  have he (a : α) : f (xs a).length a = xs a ++ ys a := by
    dsimp only [f]
    congr 1
    simp
  simpa only [he] using measurable_nat_cases (fun a => (xs a).length)
    (measurable_finiteList_length.comp hx) f hm

end SqrtDiffusion.Algorithm.Execution
