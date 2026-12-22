import DiffusionLower.Revision20261203.PreprocessingSequentialAlgorithm

/-! Seedwise replay of the compiler: before the first program stops the
compiled execution agrees with it; afterward it appends exactly the
second program's response tape. No fake response is ever read. -/
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000

variable {X Y Q R Z O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace Z] [MeasurableSpace O] [Inhabited R] [Inhabited O]
variable (A : Algorithm X Q R Z) (B : Algorithm ((X × Z) × Y) Q R O)

def sequentialActualFreshSeed (f : Q → R) (p : X × Y) (k : ℕ) : (X × Z) × Y :=
  ((p.1,A.out k p.1 (A.transcript f p.1 k)),p.2)

theorem sequential_first_stop_before (f : Q → R) (p : X × Y) (n : ℕ)
    (h : ∀ j≤n, A.stopped f p.1 j=false) :
    sequentialFirstStop A n p.1 ((sequentialAlgorithm A B).transcript f p n)=n+1 := by
  rw [sequential_transcript_before A B f p n (fun j hj => h j hj.le)]
  apply sequentialFirstStop_eq_none A
  intro j hj
  rw [sequentialPrefix_transcript_le A f p.1 n j hj]
  exact h j hj

theorem sequential_stopped_before (f : Q → R) (p : X × Y) (n : ℕ)
    (h : ∀ j≤n, A.stopped f p.1 j=false) :
    (sequentialAlgorithm A B).stopped f p n=false := by
  unfold Algorithm.stopped
  change sequentialStopAt A B
    (sequentialFirstStop A n p.1 ((sequentialAlgorithm A B).transcript f p n))
    (p,(sequentialAlgorithm A B).transcript f p n)=false
  rw [sequential_first_stop_before A B f p n h]
  simp [sequentialStopAt]

theorem sequential_transcript_after (f : Q → R) (p : X × Y) (k : ℕ)
    (hK : A.stopped f p.1 k=true) (hBefore : ∀ j<k, A.stopped f p.1 j=false) (l : ℕ) :
    let t := (sequentialAlgorithm A B).transcript f p (k+l)
    (∀ j≤k, sequentialPrefix t j=A.transcript f p.1 j) ∧
      sequentialSuffix t k l=B.transcript f (sequentialActualFreshSeed A f p k) l := by
  induction l with
  | zero =>
    dsimp only [Nat.add_zero]
    rw [sequential_transcript_before A B f p k hBefore]
    exact ⟨fun j hj => sequentialPrefix_transcript_le A f p.1 k j hj,
      sequentialSuffix_zero _ _⟩
  | succ l ih =>
    let G := sequentialAlgorithm A B
    let t := G.transcript f p (k+l)
    let z := sequentialActualFreshSeed A f p k
    have hp : ∀ j≤k, sequentialPrefix t j=A.transcript f p.1 j := ih.1
    have hs : sequentialSuffix t k l=B.transcript f z l := ih.2
    have hCut : sequentialFirstStop A (k+l) p.1 t=k := by
      apply sequentialFirstStop_eq_some A (by omega)
      · rw [hp k le_rfl]
        exact hK
      · intro j hj
        rw [hp j hj.le]
        exact hBefore j hj
    have hSeed : sequentialFreshSeed A (p,t) k=z := by
      unfold sequentialFreshSeed z sequentialActualFreshSeed
      rw [hp k le_rfl]
    have hQuery : G.query (k+l) p t=B.query l z (B.transcript f z l) := by
      change sequentialQueryAt A B (sequentialFirstStop A (k+l) p.1 t) (p,t)=_
      rw [hCut]
      have hLe : k≤k+l := by omega
      simp only [sequentialQueryAt,ite_eq_left hLe,hSeed]
      calc
        _ = B.query l z (sequentialSuffix t k l) :=
          congrArg (fun j => B.query j z (sequentialSuffix t k j)) (show k+l-k=l by omega)
        _ = _ := congrArg (B.query l z) hs
    let a := f (B.query l z (B.transcript f z l))
    have hNext : G.transcript f p (k+(l+1))=Fin.snoc (α:=fun _ => R) t a := by
      change G.transcript f p (k+l+1)=_
      rw [Algorithm.transcript_succ,hQuery]
    change (∀ j≤k, sequentialPrefix (G.transcript f p (k+(l+1))) j=A.transcript f p.1 j) ∧
      sequentialSuffix (G.transcript f p (k+(l+1))) k (l+1)=B.transcript f z (l+1)
    rw [hNext]
    refine ⟨fun j hj => (sequentialPrefix_snoc (hj.trans (by omega)) t a).trans (hp j hj),?_⟩
    rw [sequentialSuffix_snoc rfl,hs,B.transcript_succ]

theorem sequential_stopped_after (f : Q → R) (p : X × Y) (k l : ℕ)
    (hK : A.stopped f p.1 k=true) (hBefore : ∀ j<k, A.stopped f p.1 j=false) :
    (sequentialAlgorithm A B).stopped f p (k+l)=
      B.stopped f (sequentialActualFreshSeed A f p k) l := by
  let t := (sequentialAlgorithm A B).transcript f p (k+l)
  let z := sequentialActualFreshSeed A f p k
  have hp : ∀ j≤k, sequentialPrefix t j=A.transcript f p.1 j :=
    (sequential_transcript_after A B f p k hK hBefore l).1
  have hs : sequentialSuffix t k l=B.transcript f z l :=
    (sequential_transcript_after A B f p k hK hBefore l).2
  have hCut : sequentialFirstStop A (k+l) p.1 t=k := by
    apply sequentialFirstStop_eq_some A (by omega)
    · rw [hp k le_rfl]
      exact hK
    · intro j hj
      rw [hp j hj.le]
      exact hBefore j hj
  have hSeed : sequentialFreshSeed A (p,t) k=z := by
    unfold sequentialFreshSeed z sequentialActualFreshSeed
    rw [hp k le_rfl]
  change sequentialStopAt A B (sequentialFirstStop A (k+l) p.1 t) (p,t)=B.stop l z (B.transcript f z l)
  rw [hCut]
  have hLe : k≤k+l := by omega
  simp only [sequentialStopAt,ite_eq_left hLe,hSeed]
  calc
    _ = B.stop l z (sequentialSuffix t k l) :=
      congrArg (fun j => B.stop j z (sequentialSuffix t k j)) (show k+l-k=l by omega)
    _ = _ := congrArg (B.stop l z) hs

theorem sequential_out_after (f : Q → R) (p : X × Y) (k l : ℕ)
    (hK : A.stopped f p.1 k=true) (hBefore : ∀ j<k, A.stopped f p.1 j=false) :
    (sequentialAlgorithm A B).out (k+l) p ((sequentialAlgorithm A B).transcript f p (k+l))=
      B.out l (sequentialActualFreshSeed A f p k) (B.transcript f (sequentialActualFreshSeed A f p k) l) := by
  let t := (sequentialAlgorithm A B).transcript f p (k+l)
  let z := sequentialActualFreshSeed A f p k
  have hp : ∀ j≤k, sequentialPrefix t j=A.transcript f p.1 j :=
    (sequential_transcript_after A B f p k hK hBefore l).1
  have hs : sequentialSuffix t k l=B.transcript f z l :=
    (sequential_transcript_after A B f p k hK hBefore l).2
  have hCut : sequentialFirstStop A (k+l) p.1 t=k := by
    apply sequentialFirstStop_eq_some A (by omega)
    · rw [hp k le_rfl]
      exact hK
    · intro j hj
      rw [hp j hj.le]
      exact hBefore j hj
  have hSeed : sequentialFreshSeed A (p,t) k=z := by
    unfold sequentialFreshSeed z sequentialActualFreshSeed
    rw [hp k le_rfl]
  change sequentialOutAt A B (sequentialFirstStop A (k+l) p.1 t) (p,t)=B.out l z (B.transcript f z l)
  rw [hCut]
  have hLe : k≤k+l := by omega
  simp only [sequentialOutAt,ite_eq_left hLe,hSeed]
  calc
    _ = B.out l z (sequentialSuffix t k l) :=
      congrArg (fun j => B.out j z (sequentialSuffix t k j)) (show k+l-k=l by omega)
    _ = _ := congrArg (B.out l z) hs

end
end DiffusionLower.Revision20261203
