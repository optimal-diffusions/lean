import SqrtDiffusion.CurrentMatching.ExactProductClean

/-! The first phase collects the literal N independent repeated-prior
draws. Each requested clean draw uses its own fixed independent tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
variable {M n J N : ℕ} [NeZero M] {Ω : Type*} [MeasurableSpace Ω]

abbrev CollectorSeed (M n J N : ℕ) (Ω : Type*) := (Fin N → CleanSeed M n J) × Ω

def cleanDefault (M n J : ℕ) [NeZero M] : CleanSeed M n J := fun _ => ((0,0),0)

def collector (M n J N : ℕ) [NeZero M] (Ω : Type*) [MeasurableSpace Ω] :
    Algorithm (CollectorSeed M n J N Ω) (CleanSeed M n J) (Euc (dim n J)) Unit where
  query i ω _ := if h : i<N then ω.1 ⟨i,h⟩ else cleanDefault M n J
  stop _ _ _ := false
  out _ _ _ := ()
  measurable_query i := by
    by_cases h : i<N
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (⟨i,h⟩ : Fin N)).comp (measurable_fst.comp measurable_fst)
    · simp only [dite_eq_right h]
      exact measurable_const
  measurable_stop _ := measurable_const
  measurable_out _ := measurable_const

theorem collector_transcript_prefix (f : CleanSeed M n J → Euc (dim n J))
    (ω : CollectorSeed M n J N Ω) (m : ℕ) (hm : m≤N) :
    (collector M n J N Ω).transcript f ω m = fun i => f (ω.1 ⟨i.val,i.isLt.trans_le hm⟩) := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [Algorithm.transcript_succ]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      simp only [collector,show m<N from Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm,dite_eq_left]
      rfl
    · rw [Fin.snoc_castSucc,ih (Nat.le_trans (Nat.le_succ m) hm)]
      rfl

theorem collector_transcript (f : CleanSeed M n J → Euc (dim n J))
    (ω : CollectorSeed M n J N Ω) :
    (collector M n J N Ω).transcript f ω N = fun i => f (ω.1 i) :=
  collector_transcript_prefix f ω N le_rfl

theorem clean_schedule_length (J N : ℕ) [NeZero J] (zPlus zMinus : Fin M → Euc n) (B : ℝ) :
    (schedule (collector M n J N Ω) (cleanImplementation zPlus zMinus B J) N).length = J*N := by
  rw [schedule_length,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos J)]

theorem clean_schedule_data (zPlus zMinus : Fin M → Euc n) (B : ℝ)
    [NeZero J] (u : Euc M) (ω : CollectorSeed M n J N Ω)
    (init : ℕ → Euc (dim n J)) (v : Fin (Fintype.card (Fin J)-1+1) → ℝ) :
    let w := (schedule (collector M n J N Ω) (cleanImplementation zPlus zMinus B J) N).foldl
      (fun s r => r.run u s) ((ω,init),v)
    w.1.1=ω ∧ transcriptAt w.1 N = fun i => cleanSample zPlus zMinus B J u (ω.1 i) := by
  have h := schedule_transcript (collector M n J N Ω) (cleanImplementation zPlus zMinus B J) u N ω init v
  simpa only [collector_transcript,cleanImplementation_field] using h

end SqrtDiffusion.CurrentMatching.ExactProduct
