import DiffusionLower.Revision20261203.PreprocessingSequentialReplay

/-! The sequential compiler preserves total counts for every seed,
including nonhalting runs. On jointly stopped runs its output equals
the actual original second-stage output. -/
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

private theorem sequential_haltTime_data {X Q R Z : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    [MeasurableSpace R] [MeasurableSpace Z] (A : Algorithm X Q R Z)
    {f : Q → R} {x : X} (h : A.Halts f x) :
    A.stopped f x (A.haltTime f x)=true ∧ (∀ j<A.haltTime f x, A.stopped f x j=false) := by
  have hT : A.haltTime f x=Nat.find h := by simp [Algorithm.haltTime,h]
  rw [hT]
  exact ⟨Nat.find_spec h,fun j hj => Bool.eq_false_iff.2 (Nat.find_min h hj)⟩

private theorem sequential_haltTime_of_exact_stop {X Q R Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace Z] (A : Algorithm X Q R Z) {f : Q → R}
    {x : X} {k : ℕ} (hs : A.stopped f x k=true) (hBefore : ∀ j<k, A.stopped f x j=false) :
    A.haltTime f x=k := by
  let h : A.Halts f x := ⟨k,hs⟩
  rw [show A.haltTime f x=Nat.find h by simp [Algorithm.haltTime,h]]
  refine le_antisymm (Nat.find_le hs) ?_
  by_contra! hlt
  have H := hBefore (Nat.find h) hlt
  rw [Nat.find_spec h] at H
  contradiction

variable {X Y Q R Z O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace Z] [MeasurableSpace O] [Inhabited R] [Inhabited O]
variable (A : Algorithm X Q R Z) (B : Algorithm ((X × Z) × Y) Q R O)

def sequentialStoredSeed (f : Q → R) (p : X × Y) : (X × Z) × Y :=
  ((p.1,A.result f p.1),p.2)

theorem sequential_queryCount_and_result (f : Q → R) (p : X × Y) :
    let z := sequentialStoredSeed A f p
    (sequentialAlgorithm A B).queryCount f p=A.queryCount f p.1+B.queryCount f z ∧
    (A.Halts f p.1 → B.Halts f z →
      (sequentialAlgorithm A B).result f p=B.result f z) := by
  intro z
  let G := sequentialAlgorithm A B
  change G.queryCount f p=_ ∧ _
  by_cases ha : A.Halts f p.1
  · let k := A.haltTime f p.1
    obtain ⟨hStop,hBefore⟩ := sequential_haltTime_data A ha
    have hz : sequentialActualFreshSeed A f p k=z := rfl
    have hEarly (n : ℕ) (hn : n<k) : G.stopped f p n=false :=
      sequential_stopped_before A B f p n (fun j hj => hBefore j (hj.trans_lt hn))
    have hLate (l : ℕ) : G.stopped f p (k+l)=B.stopped f z l := by
      rw [← hz]
      exact sequential_stopped_after A B f p k l hStop hBefore
    by_cases hb : B.Halts f z
    · let l := B.haltTime f z
      obtain ⟨hSecond,hSecondBefore⟩ := sequential_haltTime_data B hb
      have hFinal : G.stopped f p (k+l)=true := (hLate l).trans hSecond
      have hFirst (n : ℕ) (hn : n<k+l) : G.stopped f p n=false := by
        by_cases hnk : n<k
        · exact hEarly n hnk
        · have hEq : n=k+(n-k) := by omega
          have hLow : n-k<l := by omega
          calc
            _ = G.stopped f p (k+(n-k)) := congrArg (G.stopped f p) hEq
            _ = _ := (hLate _).trans (hSecondBefore _ hLow)
      let hG : G.Halts f p := ⟨k+l,hFinal⟩
      have hT : G.haltTime f p=k+l := sequential_haltTime_of_exact_stop G hFinal hFirst
      refine ⟨?_,fun _ _ => ?_⟩
      · rw [G.queryCount_eq_haltTime hG,A.queryCount_eq_haltTime ha,B.queryCount_eq_haltTime hb,hT,Nat.cast_add]
      · change G.result f p=B.result f z
        rw [Algorithm.result,hT,Algorithm.result,← hz]
        exact sequential_out_after A B f p k l hStop hBefore
    · have hG : ¬ G.Halts f p := by
        rintro ⟨n,hn⟩
        by_cases hnk : n<k
        · rw [hEarly n hnk] at hn
          contradiction
        · have hEq : n=k+(n-k) := by omega
          apply hb
          exact ⟨n-k,(hLate _).symm.trans (hEq ▸ hn)⟩
      exact ⟨by rw [G.queryCount_eq_top_of_not_halts hG,B.queryCount_eq_top_of_not_halts hb,add_top],
        fun _ h => (hb h).elim⟩
  · have hG : ¬G.Halts f p := by
      rintro ⟨n,hn⟩
      have H : ∀ j≤n, A.stopped f p.1 j=false :=
        fun j _ => Bool.eq_false_iff.2 (fun h => ha ⟨j,h⟩)
      rw [show G.stopped f p n=false from sequential_stopped_before A B f p n H] at hn
      contradiction
    exact ⟨by rw [G.queryCount_eq_top_of_not_halts hG,A.queryCount_eq_top_of_not_halts ha,top_add],
      fun h _ => (ha h).elim⟩

end
end DiffusionLower.Revision20261203
