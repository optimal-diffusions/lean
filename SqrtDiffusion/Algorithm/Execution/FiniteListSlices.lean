import SqrtDiffusion.Algorithm.Execution.FiniteListObservations

/-! # Measurable fixed slices of the unchanged full-list record space -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {X : Type*} [MeasurableSpace X]

theorem measurable_finiteList_take (m : ℕ) : Measurable (List.take m : List X → List X) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    apply measurable_from_finiteList
    intro n
    cases n with
    | zero => simpa only [List.ofFn_zero, List.take_nil] using
        (measurable_const : Measurable (fun _ : Fin 0 → X => ([] : List X)))
    | succ n =>
      simp only [List.ofFn_succ, List.take_succ_cons]
      exact measurable_finiteList_cons (measurable_pi_apply 0)
        (ih.comp ((measurable_finiteList_ofFn n).comp
          (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

theorem measurable_finiteList_drop (m : ℕ) : Measurable (List.drop m : List X → List X) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    apply measurable_from_finiteList
    intro n
    cases n with
    | zero => simpa only [List.ofFn_zero, List.drop_nil] using
        (measurable_const : Measurable (fun _ : Fin 0 → X => ([] : List X)))
    | succ n =>
      simp only [List.ofFn_succ, List.drop_succ_cons]
      exact ih.comp ((measurable_finiteList_ofFn n).comp
        (Measurable.of_eval fun i => measurable_pi_apply i.succ))

end SqrtDiffusion.Algorithm.Execution
