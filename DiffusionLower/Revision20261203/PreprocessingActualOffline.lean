import DiffusionLower.Revision20261203.PreprocessingPacketCompiler
import DiffusionLower.Model.PositiveQueries

/-! Compile the original positive-time adaptive offline score algorithm,
with its actual transcript and stop/output schedule, into exactly
`(d+1)*J` scalar rows. No fresh oracle query is included. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] {M d : ℕ}
local notation "Remember" => (Ω × (ℕ → Euc d))
local notation "Bf" => (Fin (d+1) → ℝ)

def offlineTranscriptAt (s : Remember) (n : ℕ) (i : Fin n) : Euc d := s.2 i

theorem offlineTranscriptAt_measurable (n : ℕ) :
    Measurable (fun s : Remember => offlineTranscriptAt s n) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp measurable_snd)

def offlineQueryAt (A : Algorithm Ω (PositiveQuery d) (Euc d) O) (n : ℕ)
    (s : Remember) : PositiveQuery d := A.query n s.1 (offlineTranscriptAt s n)

theorem offlineQueryAt_measurable (A : Algorithm Ω (PositiveQuery d) (Euc d) O) (n : ℕ) :
    Measurable (offlineQueryAt A n) :=
  (A.measurable_query n).comp (measurable_fst.prodMk (offlineTranscriptAt_measurable n))

def scorePacketOption (i : Fin (d+1)) : Option (Fin d) :=
  Fin.lastCases none some i

def readScorePacket (v : Bf) : Option (Fin d) → ℝ
  | none => v (Fin.last d)
  | some i => v i.castSucc

private theorem readScorePacket_measurable : Measurable (readScorePacket (d:=d)) := by
  apply Measurable.of_eval
  intro i
  cases i
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _

def actualOfflinePacket (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (zPlus zMinus : Fin M → Euc d) (B : ℝ) (n : ℕ) :
    AdaptiveMeasurementPacket Remember M d := by
  let Q := offlineQueryAt A n
  let hQ := offlineQueryAt_measurable A n
  let read := fun s : Remember × Bf =>
    signedPairScorePostprocess zPlus zMinus (Q s.1).val (readScorePacket s.2)
  have hr : Measurable read := (signedPairScorePostprocess_measurable _ _).comp
    ((hQ.comp measurable_fst).subtype_coe.prodMk (readScorePacket_measurable.comp measurable_snd))
  refine ⟨fun i s => signedPairScoreRow zPlus zMinus B (Q s).val (scorePacketOption i),
    fun s => (s.1.1,Function.update s.1.2 n (read s)),?_ ,?_⟩
  · intro i
    exact (signedPairScoreRow_measurable _ _ _ _).comp hQ.subtype_coe
  · apply (measurable_fst.comp measurable_fst).prodMk
    apply Measurable.of_eval
    intro j
    by_cases h : j=n
    · subst j
      simpa only [Function.update_self] using hr
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

def trueSignedScore (zPlus zMinus : Fin M → Euc d) (B : ℝ) (u : Euc M)
    (q : PositiveQuery d) : Euc d :=
  exactScore (signedPairPrior zPlus zMinus B u.ofLp) q.val.1 q.val.2

theorem actualOfflinePacket_action (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Algorithm Ω (PositiveQuery d) (Euc d) O) (zPlus zMinus : Fin M → Euc d)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (n : ℕ) (s : Remember) (v : Bf) :
    (((actualOfflinePacket A zPlus zMinus B n).steps).foldl (fun s r => r.run u s) (s,v)).1 =
      (s.1,Function.update s.2 n (trueSignedScore zPlus zMinus B u (offlineQueryAt A n s))) := by
  rw [AdaptiveMeasurementPacket.executes_exactly]
  let q := offlineQueryAt A n s
  let y := fun i : Fin (d+1) =>
    ⟪signedPairScoreRow zPlus zMinus B q.val (scorePacketOption i),u⟫
  change (s.1,Function.update s.2 n
    (signedPairScorePostprocess zPlus zMinus q.val (readScorePacket y))) = _
  have hy : readScorePacket y =
      (fun i => ⟪signedPairScoreRow zPlus zMinus B q.val i,u⟫) := by
    funext i
    cases i <;> simp [readScorePacket,y,scorePacketOption]
  rw [hy,signedPairScoreRows_exact hM zPlus zMinus hB q.val q.2 u hu]
  rfl

def actualOfflineScalarSchedule (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (zPlus zMinus : Fin M → Euc d) (B : ℝ) : (J : ℕ) →
      List (ScalarMeasurementStep (Remember × Bf) M)
  | 0 => []
  | J+1 => actualOfflineScalarSchedule A zPlus zMinus B J ++ (actualOfflinePacket A zPlus zMinus B J).steps

theorem actualOfflineScalarSchedule_length (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (zPlus zMinus : Fin M → Euc d) (B : ℝ) (J : ℕ) :
    (actualOfflineScalarSchedule A zPlus zMinus B J).length=(d+1)*J := by
  induction J with
  | zero => simp [actualOfflineScalarSchedule]
  | succ J ih => rw [actualOfflineScalarSchedule,List.length_append,ih,
      AdaptiveMeasurementPacket.steps_length,Nat.mul_succ]

/-- Dummy entries after an early stop can be ignored by the capped
output, which uses only prefixes up to the true stop. The stronger
simulated transcript still costs at most the same fixed cap. -/
theorem actualOfflineScalarSchedule_transcript (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Algorithm Ω (PositiveQuery d) (Euc d) O) (zPlus zMinus : Fin M → Euc d)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (J : ℕ) (ω : Ω) (init : ℕ → Euc d) (v : Bf) :
    let w := (actualOfflineScalarSchedule A zPlus zMinus B J).foldl (fun s r => r.run u s) ((ω,init),v)
    w.1.1=ω ∧ offlineTranscriptAt w.1 J=A.transcript (trueSignedScore zPlus zMinus B u) ω J := by
  induction J with
  | zero =>
    refine ⟨rfl,?_⟩
    funext i
    exact Fin.elim0 i
  | succ J ih =>
    rw [actualOfflineScalarSchedule,List.foldl_append]
    let w := (actualOfflineScalarSchedule A zPlus zMinus B J).foldl
      (fun s r => r.run u s) ((ω,init),v)
    change (w.1.1=ω ∧ offlineTranscriptAt w.1 J=
      A.transcript (trueSignedScore zPlus zMinus B u) ω J) at ih
    let w' := ((actualOfflinePacket A zPlus zMinus B J).steps).foldl (fun s r => r.run u s) (w.1,w.2)
    change w'.1.1=ω ∧ offlineTranscriptAt w'.1 (J+1)=
      A.transcript (trueSignedScore zPlus zMinus B u) ω (J+1)
    have h := actualOfflinePacket_action hM hB A zPlus zMinus u hu J w.1 w.2
    change w'.1 = _ at h
    rw [h]
    refine ⟨ih.1,?_⟩
    rw [A.transcript_succ]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      change Function.update w.1.2 J _ J = _
      rw [Function.update_self]
      unfold offlineQueryAt
      rw [ih.1,ih.2]
      rfl
    · rw [Fin.snoc_castSucc]
      change Function.update w.1.2 J _ i.val = _
      rw [Function.update_of_ne i.isLt.ne]
      exact congrFun ih.2 i

end
end DiffusionLower.Revision20261203
