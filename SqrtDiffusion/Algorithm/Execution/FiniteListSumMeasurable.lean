import SqrtDiffusion.Algorithm.Execution.FiniteListOperations

/-! # Measurable nonnegative sums over full retained finite lists -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]

/-- A parameter can be shared by all entries; no independence is used. -/
theorem measurable_finiteList_param_sum (f : H × X → ℕ) (hf : Measurable f) :
    Measurable (fun q : H × List X => (q.2.map (fun a => f (q.1, a))).sum) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have he (q : H × List X) : q.2 = [] := by
      cases q.2 with
      | nil => rfl
      | cons a as => exact isEmptyElim a
    simpa only [he, List.map_nil, List.sum_nil] using
      (measurable_const : Measurable (fun _ : H × List X => (0 : ℕ)))
  let x0 : X := Classical.choice hX
  let F (n : ℕ) (q : H × List X) : ℕ :=
    ∑ i : Fin n, f (q.1, q.2[i.val]?.getD x0)
  have hm (n : ℕ) : Measurable (F n) := by
    apply Finset.measurable_sum
    intro i _
    exact hf.comp (measurable_fst.prodMk ((measurable_finiteList_getD i.val x0).comp measurable_snd))
  have he (q : H × List X) : F q.2.length q = (q.2.map (fun a => f (q.1, a))).sum := by
    dsimp only [F]
    rw [← List.sum_ofFn]
    congr 1
    change List.ofFn ((fun a => f (q.1, a)) ∘ (fun i : Fin q.2.length => q.2[i.val]?.getD x0)) = _
    rw [← List.map_ofFn]
    congr 1
    simp
  simpa only [he] using measurable_nat_cases (fun q : H × List X => q.2.length)
    (measurable_finiteList_length.comp measurable_snd) F hm

end SqrtDiffusion.Algorithm.Execution
