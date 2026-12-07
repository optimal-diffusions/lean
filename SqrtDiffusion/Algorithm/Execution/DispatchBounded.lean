import SqrtDiffusion.Algorithm.Execution.DispatchAccounting

/-! # Uniform termination for all raw continuations, including partial score traces -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}

theorem Prefix.replies_append {p tail : ScoreProgram ι X} {t₀ t₁ : List (ScoreEvent ι)} {out : X}
    (h : Prefix p t₀ tail) (hr : Replies tail out t₁) : Replies p out (t₀ ++ t₁) := by
  induction h with
  | nil => exact hr
  | call q next raw rest ih => exact .call q next raw (ih hr)

/-- The consistency hypothesis is needed only when identifying a fixed-score interpreter. -/
theorem Replies.run_eq_of_answers {p : ScoreProgram ι X} {out : X} {trace : List (ScoreEvent ι)}
    (h : Replies p out trace) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ha : ∀ e ∈ trace, e.2 = score e.1.variance e.1.physicalPoint) : run score p = (out, trace) := by
  induction h with
  | done => rfl
  | call q next raw rest ih =>
    have hh : raw = score q.variance q.physicalPoint := ha (q, raw) (by simp)
    have ht := ih (fun e he => ha e (by simp [he]))
    simp only [run, ← hh, ht]

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "B" => dispatchCoarseCost schedule.common.J
local notation "A" => schedule.common.localAllowance

theorem dispatchProgram_atMost (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1) :
    CallsAtMost (B * (g).frontierWeight pending)
      (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) := by
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d with
  | h k ih =>
    cases pending with
    | nil => rw [dispatchProgram]; exact .done _ _
    | cons v vs =>
      rw [dispatchProgram]
      split_ifs with hb hc
      · exact .done _ _
      · let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
        have hlt := (g).frontierWeight_reject_lt a vs
        have hincl : (g).coarseInclusion a = v := testedCoarse_inclusion _ _ _ _ _
        rw [hincl, he] at hlt
        have hr := ih _ hlt ((g).coarseLeft a :: (g).coarseRight a :: vs) ((d.reserve v A).reject a) rfl
        have hb : CallsAtMost B (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a d.value
            (seeds a).1.1 (seeds a).1.2 (fun i k => (seeds a).2 (i,k))) :=
          exactCoarsePrecorrector_atMost schedule shift hx0 hx1 Cstar a _ _ _ _
        have hbound := hb.bind (fun out =>
          if out.2.2.1 then .done (.coarse a vs (d.reserve v A) out, [.coarse a out])
          else (dispatchProgram schedule shift hx0 hx1 Cstar N seeds
            ((g).coarseLeft a :: (g).coarseRight a :: vs) ((d.reserve v A).reject a)).map
              (DispatchResult.prepend (.coarse a out))) (fun out => by
            split
            · exact CallsAtMost.done (B * (g).frontierWeight ((g).coarseLeft a :: (g).coarseRight a :: vs)) _
            · simpa only [ScoreProgram.map, Nat.add_zero] using
                hr.bind (fun r => .done (DispatchResult.prepend (.coarse a out) r))
                  (fun r => CallsAtMost.done 0 _))
        convert hbound using 1
        have hw := (g).frontierWeight_reject_eq a vs
        rw [hincl, he] at hw
        rw [hw]
        ring
      · have hf := (exactFinePredictor_call_count schedule shift hx0 hx1 ⟨v,le_of_not_gt hc⟩ d.value).map
          (fun out => (DispatchBoundary.fine ⟨v,le_of_not_gt hc⟩ vs (d.reserve v A) out,
            [DispatchAttempt.fine ⟨v,le_of_not_gt hc⟩ out]))
        apply hf.atMost.mono
        have hB := dispatchFineCost_le_coarse schedule.common.J
        have hp := (g).potentialWeight_pos v
        rw [(g).frontierWeight_cons] at he
        change dispatchFineCost schedule.common.J ≤ B * k
        nlinarith

theorem dispatchProgram_prefix_bound {pending d trace tail}
    (h : Prefix (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) trace tail) :
    trace.length ≤ B * (g).frontierWeight pending :=
  (dispatchProgram_atMost schedule shift hx0 hx1 Cstar N seeds pending d).prefix_length_le h

theorem dispatchProgram_prefix_done {pending d trace tail}
    (h : Prefix (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) trace tail)
    (hc : trace.length = B * (g).frontierWeight pending) : ∃ out, tail = .done out :=
  (dispatchProgram_atMost schedule shift hx0 hx1 Cstar N seeds pending d).prefix_done h hc

end SqrtDiffusion.Algorithm
