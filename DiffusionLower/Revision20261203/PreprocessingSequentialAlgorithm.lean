import DiffusionLower.Revision20261203.PreprocessingSequentialTranscript

/-! A single execution of an offline program followed by a fresh one.
The programs only see their prescribed parts of the seed and the real
oracle responses. The compiler inserts no oracle calls. -/
open MeasureTheory
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y Q R Z O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace Z] [MeasurableSpace O] [Inhabited R] [Inhabited O]
variable (A : Algorithm X Q R Z) (B : Algorithm ((X × Z) × Y) Q R O)

abbrev SeqObservation (X Y R : Type*) (n : ℕ) := (X × Y) × (Fin n → R)

def sequentialFreshSeed {n : ℕ} (p : SeqObservation X Y R n) (k : ℕ) :
    (X × Z) × Y := ((p.1.1,A.out k p.1.1 (sequentialPrefix p.2 k)),p.1.2)

theorem measurable_sequentialFreshSeed (n k : ℕ) :
    Measurable (fun p : SeqObservation X Y R n => sequentialFreshSeed A p k) := by
  have hx : Measurable (fun p : SeqObservation X Y R n => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : SeqObservation X Y R n => p.1.2) := measurable_snd.comp measurable_fst
  have hp : Measurable (fun p : SeqObservation X Y R n => sequentialPrefix p.2 k) :=
    (measurable_sequentialPrefix n k).comp measurable_snd
  exact (hx.prodMk ((A.measurable_out k).comp (hx.prodMk hp))).prodMk hy

def sequentialCut (n : ℕ) (p : SeqObservation X Y R n) : ℕ :=
  sequentialFirstStop A n p.1.1 p.2

theorem measurable_sequentialCut (n : ℕ) : Measurable (sequentialCut (Y:=Y) A n) :=
  (measurable_sequentialFirstStop A n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

def sequentialQueryAt {n : ℕ} (k : ℕ) (p : SeqObservation X Y R n) : Q :=
  if k≤n then B.query (n-k) (sequentialFreshSeed A p k) (sequentialSuffix p.2 k (n-k))
  else A.query n p.1.1 p.2

def sequentialStopAt {n : ℕ} (k : ℕ) (p : SeqObservation X Y R n) : Bool :=
  if k≤n then B.stop (n-k) (sequentialFreshSeed A p k) (sequentialSuffix p.2 k (n-k))
  else false

def sequentialOutAt {n : ℕ} (k : ℕ) (p : SeqObservation X Y R n) : O :=
  if k≤n then B.out (n-k) (sequentialFreshSeed A p k) (sequentialSuffix p.2 k (n-k))
  else default

theorem measurable_sequentialAfter (n k : ℕ) :
    Measurable (fun p : SeqObservation X Y R n =>
      (sequentialFreshSeed A p k,sequentialSuffix p.2 k (n-k))) :=
  (measurable_sequentialFreshSeed A n k).prodMk ((measurable_sequentialSuffix n k _).comp measurable_snd)

omit [Inhabited O] in
theorem measurable_sequentialQueryAt (n k : ℕ) :
    Measurable (sequentialQueryAt (n:=n) A B k) := by
  unfold sequentialQueryAt
  split
  · exact (B.measurable_query _).comp (measurable_sequentialAfter A n k)
  · exact (A.measurable_query n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

omit [Inhabited O] in
theorem measurable_sequentialStopAt (n k : ℕ) :
    Measurable (sequentialStopAt (n:=n) A B k) := by
  unfold sequentialStopAt
  split
  · exact (B.measurable_stop _).comp (measurable_sequentialAfter A n k)
  · exact measurable_const

theorem measurable_sequentialOutAt (n k : ℕ) :
    Measurable (sequentialOutAt (n:=n) A B k) := by
  unfold sequentialOutAt
  split
  · exact (B.measurable_out _).comp (measurable_sequentialAfter A n k)
  · exact measurable_const

def sequentialAlgorithm : Algorithm (X × Y) Q R O where
  query n x t := sequentialQueryAt A B (sequentialCut A n (x,t)) (x,t)
  stop n x t := sequentialStopAt A B (sequentialCut A n (x,t)) (x,t)
  out n x t := sequentialOutAt A B (sequentialCut A n (x,t)) (x,t)
  measurable_query n :=
    measurable_nat_select (measurable_sequentialCut A n) (measurable_sequentialQueryAt A B n)
  measurable_stop n :=
    measurable_nat_select (measurable_sequentialCut A n) (measurable_sequentialStopAt A B n)
  measurable_out n :=
    measurable_nat_select (measurable_sequentialCut A n) (measurable_sequentialOutAt A B n)

theorem sequentialPrefix_transcript_le (f : Q → R) (x : X) (n k : ℕ) (hk : k≤n) :
    sequentialPrefix (A.transcript f x n) k=A.transcript f x k := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    subst k
    exact sequentialPrefix_self _
  | succ n ih =>
    by_cases h : k=n+1
    · subst k; exact sequentialPrefix_self _
    · have hkn : k≤n := by omega
      rw [A.transcript_succ,sequentialPrefix_snoc hkn,ih hkn]

theorem sequential_transcript_before (f : Q → R) (p : X × Y) (n : ℕ)
    (h : ∀ j<n, A.stopped f p.1 j=false) :
    (sequentialAlgorithm A B).transcript f p n=A.transcript f p.1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ j<n, A.stopped f p.1 j=false := fun j hj => h j (by omega)
    have hT := ih hp
    have hS : sequentialFirstStop A n p.1 (A.transcript f p.1 n)=n+1 := by
      apply sequentialFirstStop_eq_none
      intro j hj
      rw [sequentialPrefix_transcript_le A f p.1 n j hj]
      exact h j (by omega)
    rw [Algorithm.transcript_succ,A.transcript_succ,hT]
    change Fin.snoc (α:=fun _ => R) (A.transcript f p.1 n)
      (f (sequentialQueryAt A B (sequentialFirstStop A n p.1 (A.transcript f p.1 n))
        (p,A.transcript f p.1 n)))=_
    rw [hS]
    have hN : ¬n+1≤n := by omega
    simp only [sequentialQueryAt,ite_eq_right hN]

end
end DiffusionLower.Revision20261203
