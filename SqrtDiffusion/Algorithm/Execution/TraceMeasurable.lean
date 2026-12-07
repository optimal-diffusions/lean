import SqrtDiffusion.Algorithm.Execution.FinePredictorTrace

/-! # Product and disjoint-union measurable structures for execution data

A score query has the product structure of its real time and Euclidean point.
Stored curves use the sum of the Euler tag and a finite nodal vector. Traces use
the countable disjoint union of finite event products, transported by List.ofFn.
No unrestricted-continuation measurability is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v
variable {ι : Type u}
local notation "E" => EuclideanSpace ℝ ι

instance scoreEvaluationSpace : MeasurableSpace (Oracle.ScoreEvaluation (ι := ι)) :=
  MeasurableSpace.comap (fun q => (q.time, q.point)) inferInstance

instance fineStoredSpace (J : ℕ) : MeasurableSpace (FineStored J ι) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0,u} (Fin J → E)) inferInstance

/-- The countable coproduct of finite product sigma-algebras, via the actual list constructors. -/
instance scoreTraceSpace : MeasurableSpace (List (ScoreEvent ι)) :=
  ⨅ n : ℕ, MeasurableSpace.map (List.ofFn : (Fin n → ScoreEvent ι) → List (ScoreEvent ι)) inferInstance

/-- This is exactly the coproduct sigma-algebra: every finite-length section is measurable. -/
theorem measurableSet_scoreTrace_iff (A : Set (List (ScoreEvent ι))) :
    MeasurableSet A ↔ ∀ n : ℕ,
      MeasurableSet ((List.ofFn : (Fin n → ScoreEvent ι) → List (ScoreEvent ι)) ⁻¹' A) := by
  change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map
    (List.ofFn : (Fin n → ScoreEvent ι) → List (ScoreEvent ι)) inferInstance) A ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

variable {α : Type v} [MeasurableSpace α]

theorem measurable_scoreQuery {t : α → ℝ} {point : α → E}
    (ht : Measurable t) (hp : Measurable point) :
    Measurable (fun a => (⟨t a, point a⟩ : Oracle.ScoreEvaluation (ι := ι))) := by
  apply measurable_comap_iff.2
  exact ht.prodMk hp

theorem measurable_someFine {J : ℕ} {v : α → Fin J → E} (hv : Measurable v) :
    Measurable (fun a => (some (v a) : FineStored J ι)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp hv

theorem measurable_scoreTrace_ofFn {n : ℕ} {f : α → Fin n → ScoreEvent ι}
    (hf : ∀ i, Measurable (fun a => f a i)) :
    Measurable (fun a => List.ofFn (f a)) := by
  have hm : Measurable (List.ofFn : (Fin n → ScoreEvent ι) → List (ScoreEvent ι)) :=
    Measurable.of_le_map (iInf_le _ n)
  exact hm.comp (Measurable.of_eval hf)

/-- Flattening a fixed rectangular array is just one fixed finite product map. -/
theorem measurable_scoreTrace_rows {K M : ℕ} (hM : 0 < M)
    {f : α → Fin K → Fin M → ScoreEvent ι}
    (hf : ∀ k j, Measurable (fun a => f a k j)) :
    Measurable (fun a => (List.ofFn fun k : Fin K => List.ofFn (f a k)).flatten) := by
  let flat (a : α) (i : Fin (K * M)) : ScoreEvent ι :=
    f a ⟨i.val / M, (Nat.div_lt_iff_lt_mul hM).2 i.isLt⟩ ⟨i.val % M, Nat.mod_lt _ hM⟩
  have hm : Measurable (fun a => List.ofFn (flat a)) :=
    measurable_scoreTrace_ofFn (fun i => hf _ _)
  have he (a : α) : List.ofFn (flat a) =
      (List.ofFn fun k : Fin K => List.ofFn (f a k)).flatten := by
    rw [List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext k
    apply congrArg List.ofFn
    funext j
    dsimp [flat]
    congr 1
    · apply Fin.ext
      change (k.val * M + j.val) / M = k.val
      rw [Nat.mul_comm k.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa only [he] using hm

/-- Adding the fixed initial cache event to the rectangular iteration trace. -/
theorem measurable_scoreTrace_head_rows {K M : ℕ} (hM : 0 < M)
    {head : α → ScoreEvent ι} (hh : Measurable head)
    {f : α → Fin K → Fin M → ScoreEvent ι}
    (hf : ∀ k j, Measurable (fun a => f a k j)) :
    Measurable (fun a => head a :: (List.ofFn fun k : Fin K => List.ofFn (f a k)).flatten) := by
  let flat (a : α) (i : Fin (K * M)) : ScoreEvent ι :=
    f a ⟨i.val / M, (Nat.div_lt_iff_lt_mul hM).2 i.isLt⟩ ⟨i.val % M, Nat.mod_lt _ hM⟩
  let all (a : α) (i : Fin (K * M + 1)) : ScoreEvent ι :=
    Fin.cases (motive := fun _ => ScoreEvent ι) (head a) (flat a) i
  have hm : Measurable (fun a => List.ofFn (all a)) := by
    apply measurable_scoreTrace_ofFn
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hh
    · exact hf _ _
  have he (a : α) : List.ofFn (all a) =
      head a :: (List.ofFn fun k : Fin K => List.ofFn (f a k)).flatten := by
    rw [List.ofFn_succ]
    change head a :: List.ofFn (flat a) = _
    congr 1
    rw [List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext k
    apply congrArg List.ofFn
    funext j
    dsimp [flat]
    congr 1
    · apply Fin.ext
      change (k.val * M + j.val) / M = k.val
      rw [Nat.mul_comm k.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa only [he] using hm

end SqrtDiffusion.Algorithm.Execution
