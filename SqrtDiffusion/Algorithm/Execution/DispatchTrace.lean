import SqrtDiffusion.Algorithm.Execution.DispatchProgram

/-! # Derived raw operational traces of the constructed pre-corrector program -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance
local notation "asCoarse" => ShiftedGrid.testedCoarse (exactGrid schedule shift hx0 hx1) schedule.hF_pos (by decide : 1 ≤ 3)

/-- A derived trace characterization; callers do not supply this to construct the program. -/
inductive DispatchTrace : List (ExactPotentialAddress schedule shift hx0 hx1) →
    ExactControllerMemory schedule shift hx0 hx1 → DispatchResult schedule shift hx0 hx1 →
    List (ScoreEvent (Fin data.d)) → Prop where
  | completed (d) : DispatchTrace [] d (.completed d, []) []
  | exhausted (v vs d) (hb : (N : ℝ) < d.reserved + A) :
      DispatchTrace (v :: vs) d (.exhausted v vs d, []) []
  | fine (v vs d) (hb : d.reserved + A ≤ N) (hf : ((g).intervalView v).length ≤ schedule.hF)
      (out trace)
      (hr : Replies (exactFinePredictorProgram schedule shift hx0 hx1 ⟨v, hf⟩ d.value) out trace) :
      DispatchTrace (v :: vs) d
        (.fine ⟨v, hf⟩ vs (d.reserve v A) out, [.fine ⟨v, hf⟩ out]) trace
  | coarseReady (v vs d) (hb : d.reserved + A ≤ N) (hc : schedule.hF < ((g).intervalView v).length)
      (out trace)
      (hr : Replies (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar (asCoarse v hc)
        d.value (seeds (asCoarse v hc)).1.1 (seeds (asCoarse v hc)).1.2
        (fun i k => (seeds (asCoarse v hc)).2 (i,k))) out trace)
      (hp : out.2.2.1 = true) :
      DispatchTrace (v :: vs) d
        (.coarse (asCoarse v hc) vs (d.reserve v A) out, [.coarse (asCoarse v hc) out]) trace
  | coarseReject (v vs d) (hb : d.reserved + A ≤ N) (hc : schedule.hF < ((g).intervalView v).length)
      (out t₀ result t₁)
      (hr : Replies (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar (asCoarse v hc)
        d.value (seeds (asCoarse v hc)).1.1 (seeds (asCoarse v hc)).1.2
        (fun i k => (seeds (asCoarse v hc)).2 (i,k))) out t₀)
      (hp : out.2.2.1 = false)
      (rest : DispatchTrace ((g).coarseLeft (asCoarse v hc) :: (g).coarseRight (asCoarse v hc) :: vs)
        ((d.reserve v A).reject (asCoarse v hc)) result t₁) :
      DispatchTrace (v :: vs) d (DispatchResult.prepend (.coarse (asCoarse v hc) out) result) (t₀ ++ t₁)

theorem dispatchTrace_of_replies {pending d result trace}
    (hr : Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace) :
    DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace := by
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending d result trace with
  | h k ih =>
    cases pending with
    | nil =>
      rw [dispatchProgram] at hr
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
      exact .completed d
    | cons v vs =>
      rw [dispatchProgram] at hr
      split_ifs at hr with hb hc
      · obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
        exact .exhausted v vs d hb
      · obtain ⟨out, t₀, t₁, hlocal, hrest, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
        by_cases hp : out.2.2.1 = true
        · simp only [hp, ite_true] at hrest
          obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hrest
          simpa only [List.append_nil] using DispatchTrace.coarseReady v vs d (le_of_not_gt hb) hc out t₀ hlocal hp
        · simp only [hp] at hrest
          obtain ⟨r, hh, rfl⟩ := (replies_map_iff _ _ _ _).mp hrest
          have hlt := (g).frontierWeight_reject_lt (asCoarse v hc) vs
          rw [testedCoarse_inclusion, he] at hlt
          exact .coarseReject v vs d (le_of_not_gt hb) hc out t₀ r t₁ hlocal (Bool.eq_false_iff.mpr hp)
            (ih _ hlt hh rfl)
      · obtain ⟨out, hlocal, rfl⟩ := (replies_map_iff _ _ _ _).mp hr
        exact .fine v vs d (le_of_not_gt hb) (le_of_not_gt hc) out trace hlocal

theorem DispatchTrace.replies {pending d result trace}
    (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace) :
    Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace := by
  induction h with
  | completed d => rw [dispatchProgram]; exact .done _
  | exhausted v vs d hb =>
    rw [dispatchProgram, ite_eq_left hb]
    exact .done _
  | fine v vs d hb hf out trace hr =>
    rw [dispatchProgram, ite_eq_right (not_lt_of_ge hb), dite_eq_right (not_lt_of_ge hf)]
    exact (replies_map_iff _ _ _ _).mpr ⟨out, hr, rfl⟩
  | coarseReady v vs d hb hc out trace hr hp =>
    rw [dispatchProgram, ite_eq_right (not_lt_of_ge hb), dite_eq_left hc]
    apply (replies_bind_iff _ _ _ _).mpr
    refine ⟨out, trace, [], hr, ?_, by simp⟩
    simp only [hp, ite_true]
    exact .done _
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    rw [dispatchProgram, ite_eq_right (not_lt_of_ge hb), dite_eq_left hc]
    apply (replies_bind_iff _ _ _ _).mpr
    refine ⟨out, t₀, t₁, hr, ?_, rfl⟩
    simp only [hp, Bool.false_eq_true, ite_false]
    exact (replies_map_iff _ _ _ _).mpr ⟨result, ih, rfl⟩

theorem dispatchProgram_replies_iff {pending d result trace} :
    Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace ↔
      DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace :=
  ⟨dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds,
    DispatchTrace.replies schedule shift hx0 hx1 Cstar N seeds⟩

end SqrtDiffusion.Algorithm
