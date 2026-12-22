import DiffusionLower.Revision20261203.PreprocessingPacketCompiler

/-! A finite affine scalar implementation of an oracle compiles the
original adaptive transcript, with no additional commit measurement. -/
noncomputable section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactLinear
open DiffusionLower DiffusionLower.Revision20261203
variable {M k : ℕ} {Q R Ω O : Type*} [MeasurableSpace Q] [MeasurableSpace R]
  [MeasurableSpace Ω] [MeasurableSpace O]

structure ScalarOracle (M : ℕ) (Q R : Type*) [MeasurableSpace Q] [MeasurableSpace R] (k : ℕ) where
  row : Fin (k+1) → Q → Euc M
  recover : Q × (Fin (k+1) → ℝ) → R
  row_measurable : ∀ i, Measurable (row i)
  recover_measurable : Measurable recover

def ScalarOracle.field (P : ScalarOracle M Q R k) (u : Euc M) (q : Q) : R :=
  P.recover (q,fun i => ⟪P.row i q,u⟫)

abbrev Remember (Ω R : Type*) := Ω × (ℕ → R)
abbrev Buffer (k : ℕ) := Fin (k+1) → ℝ

def transcriptAt (s : Remember Ω R) (n : ℕ) (i : Fin n) : R := s.2 i

theorem measurable_transcriptAt (n : ℕ) : Measurable (fun s : Remember Ω R => transcriptAt s n) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd

def queryAt (A : Algorithm Ω Q R O) (n : ℕ) (s : Remember Ω R) : Q := A.query n s.1 (transcriptAt s n)

theorem measurable_queryAt (A : Algorithm Ω Q R O) (n : ℕ) : Measurable (queryAt A n) :=
  (A.measurable_query n).comp (measurable_fst.prodMk (measurable_transcriptAt n))

def packet (A : Algorithm Ω Q R O) (P : ScalarOracle M Q R k) (n : ℕ) :
    AdaptiveMeasurementPacket (Remember Ω R) M k := by
  let q := queryAt A n
  have hq := measurable_queryAt A n
  let read := fun p : Remember Ω R × Buffer k => P.recover (q p.1,p.2)
  have hr : Measurable read := P.recover_measurable.comp ((hq.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun i s => P.row i (q s),fun p => (p.1.1,Function.update p.1.2 n (read p)),?_,?_⟩
  · intro i
    exact (P.row_measurable i).comp hq
  · apply (measurable_fst.comp measurable_fst).prodMk
    apply Measurable.of_eval
    intro j
    by_cases h : j=n
    · subst j
      simpa only [Function.update_self] using hr
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

theorem packet_action (A : Algorithm Ω Q R O) (P : ScalarOracle M Q R k)
    (u : Euc M) (n : ℕ) (s : Remember Ω R) (v : Buffer k) :
    (((packet A P n).steps).foldl (fun s r => r.run u s) (s,v)).1 =
      (s.1,Function.update s.2 n (P.field u (queryAt A n s))) := by
  rw [AdaptiveMeasurementPacket.executes_exactly]
  rfl

def schedule (A : Algorithm Ω Q R O) (P : ScalarOracle M Q R k) : (N : ℕ) →
    List (ScalarMeasurementStep (Remember Ω R × Buffer k) M)
  | 0 => []
  | N+1 => schedule A P N ++ (packet A P N).steps

theorem schedule_length (A : Algorithm Ω Q R O) (P : ScalarOracle M Q R k) (N : ℕ) :
    (schedule A P N).length=(k+1)*N := by
  induction N with
  | zero => simp [schedule]
  | succ N ih => rw [schedule,List.length_append,ih,AdaptiveMeasurementPacket.steps_length,Nat.mul_succ]

theorem schedule_transcript (A : Algorithm Ω Q R O) (P : ScalarOracle M Q R k)
    (u : Euc M) (N : ℕ) (ω : Ω) (init : ℕ → R) (v : Buffer k) :
    let w := (schedule A P N).foldl (fun s r => r.run u s) ((ω,init),v)
    w.1.1=ω ∧ transcriptAt w.1 N=A.transcript (P.field u) ω N := by
  induction N with
  | zero =>
    refine ⟨rfl,?_⟩
    funext i
    exact Fin.elim0 i
  | succ N ih =>
    rw [schedule,List.foldl_append]
    let w := (schedule A P N).foldl (fun s r => r.run u s) ((ω,init),v)
    change (w.1.1=ω ∧ transcriptAt w.1 N=A.transcript (P.field u) ω N) at ih
    let w' := ((packet A P N).steps).foldl (fun s r => r.run u s) (w.1,w.2)
    change w'.1.1=ω ∧ transcriptAt w'.1 (N+1)=A.transcript (P.field u) ω (N+1)
    have h := packet_action A P u N w.1 w.2
    change w'.1 = _ at h
    rw [h]
    refine ⟨ih.1,?_⟩
    rw [A.transcript_succ]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      change Function.update w.1.2 N _ N = _
      rw [Function.update_self]
      unfold queryAt
      rw [ih.1,ih.2]
      rfl
    · rw [Fin.snoc_castSucc]
      change Function.update w.1.2 N _ i.val = _
      rw [Function.update_of_ne i.isLt.ne]
      exact congrFun ih.2 i

end SqrtDiffusion.CurrentMatching.ExactLinear
