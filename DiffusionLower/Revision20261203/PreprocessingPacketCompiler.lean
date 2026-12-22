import DiffusionLower.Revision20261203.PreprocessingExactCount

/-! A vector response requested by the concrete sampler is compiled into
sequential scalar reads with the exact packet size, not an extra commit
measurement. Between rows the query state is held fixed. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S] {k M : ℕ}
local notation "Buffer" => (Fin (k+1) → ℝ)
local notation "State" => (S × Buffer)

structure AdaptiveMeasurementPacket (S : Type*) [MeasurableSpace S] (M k : ℕ) where
  row : Fin (k+1) → S → Euc M
  commit : S × (Fin (k+1) → ℝ) → S
  row_measurable : ∀ i, Measurable (row i)
  commit_measurable : Measurable commit

private theorem measurable_update_buffer (i : Fin (k+1)) :
    Measurable (fun p : State × ℝ => Function.update p.1.2 i p.2) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j=i
  · subst j
    simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : State × ℝ → ℝ))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

def AdaptiveMeasurementPacket.readStep (P : AdaptiveMeasurementPacket S M k) (i : Fin (k+1)) :
    ScalarMeasurementStep State M :=
  ⟨fun p => P.row i p.1, fun p => (p.1.1,Function.update p.1.2 i p.2),
    (P.row_measurable i).comp measurable_fst,
    (measurable_fst.comp measurable_fst).prodMk (measurable_update_buffer i)⟩

def AdaptiveMeasurementPacket.finalStep (P : AdaptiveMeasurementPacket S M k) :
    ScalarMeasurementStep State M :=
  ⟨fun p => P.row (Fin.last k) p.1, fun p =>
    let b := Function.update p.1.2 (Fin.last k) p.2
    (P.commit (p.1.1,b),b),
    (P.row_measurable _).comp measurable_fst,
    (P.commit_measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_update_buffer _))).prodMk (measurable_update_buffer _)⟩

def AdaptiveMeasurementPacket.steps (P : AdaptiveMeasurementPacket S M k) :
    List (ScalarMeasurementStep State M) :=
  List.ofFn (fun i : Fin k => P.readStep i.castSucc) ++ [P.finalStep]

theorem AdaptiveMeasurementPacket.steps_length (P : AdaptiveMeasurementPacket S M k) :
    P.steps.length=k+1 := by simp [AdaptiveMeasurementPacket.steps]

private theorem AdaptiveMeasurementPacket.fold_reads (P : AdaptiveMeasurementPacket S M k)
    (u : Euc M) (s : S) (b : Buffer) (I : List (Fin (k+1))) :
    (I.map P.readStep).foldl (fun s r => r.run u s) (s,b) =
      (s,fun j => if j∈I then ⟪P.row j s,u⟫ else b j) := by
  induction I generalizing b with
  | nil => simp
  | cons i I ih =>
    change (I.map P.readStep).foldl (fun s r => r.run u s)
      (s,Function.update b i ⟪P.row i s,u⟫) = _
    rw [ih]
    congr 1
    funext j
    by_cases h : j=i
    · subst j
      by_cases hI : i∈I <;> simp [hI]
    · simp [h]

theorem AdaptiveMeasurementPacket.executes_exactly (P : AdaptiveMeasurementPacket S M k)
    (u : Euc M) (s : S) (b : Buffer) :
    P.steps.foldl (fun s r => r.run u s) (s,b) =
      (P.commit (s,fun j => ⟪P.row j s,u⟫),fun j => ⟪P.row j s,u⟫) := by
  unfold AdaptiveMeasurementPacket.steps
  rw [List.foldl_append]
  have h : List.ofFn (fun i : Fin k => P.readStep i.castSucc) =
      (List.ofFn (fun i : Fin k => i.castSucc)).map P.readStep := by simp [List.map_ofFn,Function.comp_def]
  rw [h,P.fold_reads]
  let b' := fun j : Fin (k+1) => if j ∈ List.ofFn (fun i : Fin k => i.castSucc)
    then ⟪P.row j s,u⟫ else b j
  change (P.commit (s,Function.update b' (Fin.last k) ⟪P.row (Fin.last k) s,u⟫),
    Function.update b' (Fin.last k) ⟪P.row (Fin.last k) s,u⟫) = _
  have hFull : Function.update b' (Fin.last k) ⟪P.row (Fin.last k) s,u⟫ =
      (fun j => ⟪P.row j s,u⟫) := by
    funext j
    by_cases hl : j=Fin.last k
    · simp [hl]
    · have hj : j.val < k := by
        have hVal : j.val ≠ k := by
          intro hv
          exact hl (Fin.ext hv)
        omega
      have hJ : j∈List.ofFn (fun i : Fin k => i.castSucc) := by
        apply List.mem_ofFn.2
        exact ⟨⟨j.val,hj⟩,rfl⟩
      rw [Function.update_of_ne hl]
      unfold b'
      rw [ite_eq_left hJ]
  rw [hFull]

end
end DiffusionLower.Revision20261203
