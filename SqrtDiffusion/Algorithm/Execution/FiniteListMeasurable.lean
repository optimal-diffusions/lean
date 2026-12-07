import SqrtDiffusion.Algorithm.Execution.MomentDataMeasurable
import Mathlib.Data.List.OfFn

/-! # The full finite-product coproduct space on arbitrary recorded lists

This extends the identical CP6/CP7 query/trace construction. Its low-priority
instance does not replace their existing instances. Every length and every
stored coordinate remains measurable; the encoding is the existing bijection
`List.equivSigmaTuple`, not a quotient of the data.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
universe u v
variable {X : Type u} [MeasurableSpace X]

instance (priority := low) finiteListSpace : MeasurableSpace (List X) :=
  ⨅ n : ℕ, MeasurableSpace.map (List.ofFn : (Fin n → X) → List X) inferInstance

theorem measurableSet_finiteList_iff (A : Set (List X)) :
    MeasurableSet A ↔ ∀ n : ℕ, MeasurableSet ((List.ofFn : (Fin n → X) → List X) ⁻¹' A) := by
  change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map
    (List.ofFn : (Fin n → X) → List X) inferInstance) A ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

theorem measurable_finiteList_ofFn (n : ℕ) :
    Measurable (List.ofFn : (Fin n → X) → List X) :=
  Measurable.of_le_map (iInf_le _ n)

theorem measurable_from_finiteList {Y : Type v} [MeasurableSpace Y] (f : List X → Y)
    (hf : ∀ n : ℕ, Measurable (fun v : Fin n → X => f (List.ofFn v))) : Measurable f := by
  intro A hA
  exact (measurableSet_finiteList_iff _).2 (fun n => hf n hA)

theorem measurable_finiteList_length : Measurable (List.length : List X → ℕ) := by
  apply measurable_from_finiteList
  intro n
  simpa only [List.length_ofFn] using (measurable_const : Measurable (fun _ : Fin n → X => n))

theorem measurable_finiteList_getD (i : ℕ) (x0 : X) :
    Measurable (fun xs : List X => xs[i]?.getD x0) := by
  apply measurable_from_finiteList
  intro n
  by_cases hi : i < n
  · simpa [List.getElem?_ofFn, hi] using (measurable_pi_apply (⟨i, hi⟩ : Fin n))
  · simp [hi]

def finiteListMeasurableEquiv : List X ≃ᵐ (Σ n, Fin n → X) where
  toEquiv := List.equivSigmaTuple
  measurable_toFun := by
    apply measurable_from_finiteList
    intro n
    have he (v : Fin n → X) : List.equivSigmaTuple (List.ofFn v) = ⟨n, v⟩ :=
      List.equivSigmaTuple.apply_symm_apply ⟨n, v⟩
    have hmk : Measurable (fun v : Fin n → X => (⟨n, v⟩ : Σ k, Fin k → X)) := by
      apply Measurable.of_le_map
      change (⨅ k : ℕ, MeasurableSpace.map
        (fun v : Fin k → X => (⟨k, v⟩ : Σ j, Fin j → X)) inferInstance) ≤ _
      exact iInf_le _ n
    simpa only [he] using hmk
  measurable_invFun := by
    intro A hA
    change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance) _
    rw [MeasurableSpace.measurableSet_iInf]
    exact (measurableSet_finiteList_iff A).1 hA

variable {α : Type v} [MeasurableSpace α]

/-- Countable measurable cases with an actual measurable selected index. -/
theorem measurable_nat_cases {Y : Type*} [MeasurableSpace Y]
    (index : α → ℕ) (hi : Measurable index) (f : ℕ → α → Y)
    (hf : ∀ n, Measurable (f n)) : Measurable (fun a => f (index a) a) := by
  intro A hA
  have he : (fun a => f (index a) a) ⁻¹' A =
      ⋃ n : ℕ, {a | index a = n} ∩ (f n ⁻¹' A) := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro ha; exact ⟨index a, rfl, ha⟩
    · rintro ⟨n, hn, ha⟩; simpa only [hn] using ha
  rw [he]
  exact MeasurableSet.iUnion fun n => ((hi.eq_const n).setOf).inter (hf n hA)

theorem measurable_finiteList_cons {x : α → X} {xs : α → List X}
    (hx : Measurable x) (hxs : Measurable xs) : Measurable (fun a => x a :: xs a) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have he : (fun a => x a :: xs a) = (fun _ : α => ([] : List X)) :=
      funext fun a => isEmptyElim (x a)
    rw [he]
    exact measurable_const
  let x0 : X := Classical.choice hX
  let f (n : ℕ) (a : α) : List X := List.ofFn fun j : Fin (n + 1) =>
    Fin.cases (motive := fun _ => X) (x a) (fun i => (xs a)[i.val]?.getD x0) j
  have hm (n : ℕ) : Measurable (f n) := by
    apply (measurable_finiteList_ofFn (n + 1)).comp
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hx
    · exact (measurable_finiteList_getD i.val x0).comp hxs
  have he (a : α) : f (xs a).length a = x a :: xs a := by
    dsimp only [f]
    rw [List.ofFn_succ]
    congr 1
    simp
  simpa only [he] using measurable_nat_cases (fun a => (xs a).length)
    (measurable_finiteList_length.comp hxs) f hm

end SqrtDiffusion.Algorithm.Execution
