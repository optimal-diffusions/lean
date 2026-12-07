import SqrtDiffusion.Algorithm.Execution.FiniteListSumMeasurable
import Mathlib.Data.List.Find

/-! # Measurable ordered finite-list observations and first selected indices -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]

theorem measurable_finiteList_flatten : Measurable (List.flatten : List (List X) → List X) := by
  apply measurable_from_finiteList
  intro n
  induction n with
  | zero => simpa only [List.ofFn_zero, List.flatten_nil] using
      (measurable_const : Measurable (fun _ : Fin 0 → List X => ([] : List X)))
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact measurable_finiteList_append (measurable_pi_apply 0)
      (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ))

/-- A shared measurable parameter is preserved at every observed element. -/
theorem measurable_finiteList_param_map (f : H × X → Y) (hf : Measurable f) :
    Measurable (fun q : H × List X => q.2.map (fun a => f (q.1, a))) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have he (q : H × List X) : q.2 = [] := by
      cases q.2 with
      | nil => rfl
      | cons a as => exact isEmptyElim a
    simpa only [he, List.map_nil] using
      (measurable_const : Measurable (fun _ : H × List X => ([] : List Y)))
  let x0 : X := Classical.choice hX
  let F (n : ℕ) (q : H × List X) : List Y :=
    List.ofFn fun i : Fin n => f (q.1, q.2[i.val]?.getD x0)
  have hm (n : ℕ) : Measurable (F n) := by
    apply (measurable_finiteList_ofFn n).comp
    exact Measurable.of_eval fun i =>
      hf.comp (measurable_fst.prodMk ((measurable_finiteList_getD i.val x0).comp measurable_snd))
  have he (q : H × List X) : F q.2.length q = q.2.map (fun a => f (q.1, a)) := by
    change List.ofFn ((fun a => f (q.1, a)) ∘ (fun i : Fin q.2.length => q.2[i.val]?.getD x0)) = _
    rw [← List.map_ofFn]
    congr 1
    simp
  simpa only [he] using measurable_nat_cases (fun q : H × List X => q.2.length)
    (measurable_finiteList_length.comp measurable_snd) F hm

theorem measurable_finiteList_param_flatMap (f : H × X → List Y) (hf : Measurable f) :
    Measurable (fun q : H × List X => q.2.flatMap (fun a => f (q.1, a))) := by
  simpa only [Function.comp_def, List.flatMap_def] using
    measurable_finiteList_flatten.comp (measurable_finiteList_param_map f hf)

instance jointFailureIndexMeasurableSpace : MeasurableSpace (Option ℕ) := ⊤

instance jointFailureIndexDiscrete : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩

theorem measurable_finiteList_param_findIdx (b : H × X → Bool) (hb : Measurable b) :
    Measurable (fun q : H × List X => q.2.findIdx? (fun a => b (q.1, a))) := by
  have hf : Measurable (fun bs : List Bool => bs.findIdx? id) := by
    apply measurable_from_finiteList
    intro n
    exact measurable_of_countable _
  simpa only [Function.comp_def, List.findIdx?_map, id_eq] using
    hf.comp (measurable_finiteList_param_map b hb)

/-- Measurable sum cases with an unchanged shared parameter. -/
theorem measurable_prod_sum_elim {Z : Type*} [MeasurableSpace Z]
    (f : H × X → Z) (g : H × Y → Z) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun q : H × (X ⊕ Y) => Sum.elim (fun a => f (q.1,a)) (fun b => g (q.1,b)) q.2) := by
  convert (hf.sumElim hg).comp (MeasurableEquiv.prodSumDistrib H X Y).measurable using 1
  funext q
  rcases q with ⟨h, q⟩
  cases q <;> rfl

theorem measurable_prod_sum_cases {Z : Type*} [MeasurableSpace Z]
    (f : H × (X ⊕ Y) → Z)
    (hf : Measurable (fun q : H × X => f (q.1, Sum.inl q.2)))
    (hg : Measurable (fun q : H × Y => f (q.1, Sum.inr q.2))) : Measurable f := by
  convert measurable_prod_sum_elim _ _ hf hg using 1
  funext q
  rcases q with ⟨h, q⟩
  cases q <;> rfl

end SqrtDiffusion.Algorithm.Execution
