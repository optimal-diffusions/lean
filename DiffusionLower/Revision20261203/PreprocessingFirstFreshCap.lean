import DiffusionLower.Revision20261203.PreprocessingActualOffline
import DiffusionLower.Revision20261203.PreprocessingExactCap

/-! Suppress an entire fresh oracle if it is requested. The output still
uses independent fresh randomness, integrated into a probability kernel.
No fresh reply, score time or score-derived latent value is manufactured. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {Ω T Ωf O : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [MeasurableSpace Ωf] [MeasurableSpace O] {d : ℕ}
local notation "Offline" => (Algorithm Ω (PositiveQuery d) (Euc d) T)
local notation "Online" => (Algorithm ((Ω × T) × Ωf) (PositiveQuery d) (Euc d) O)
local notation "Remember" => (Ω × (ℕ → Euc d))

def cappedOfflineChoice (A : Offline) (s : Remember) : ℕ → Option T
  | 0 => none
  | n+1 => (cappedOfflineChoice A s n).or
      (if A.stop n s.1 (offlineTranscriptAt s n) then some (A.out n s.1 (offlineTranscriptAt s n)) else none)

theorem cappedOfflineChoice_empty_of_no_stops (A : Offline) (s : Remember) (k : ℕ)
    (h : ∀ i < k, A.stop i s.1 (offlineTranscriptAt s i)=false) :
    cappedOfflineChoice A s k=none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cappedOfflineChoice,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))), h k (Nat.lt_succ_self _)]
    rfl

theorem cappedOfflineChoice_at_first_stop (A : Offline) (s : Remember) (J k : ℕ) (hk : k<J)
    (h1 : A.stop k s.1 (offlineTranscriptAt s k)=true)
    (h0 : ∀ i < k, A.stop i s.1 (offlineTranscriptAt s i)=false) :
    cappedOfflineChoice A s J=some (A.out k s.1 (offlineTranscriptAt s k)) := by
  induction J with
  | zero => omega
  | succ J ih =>
    by_cases h : k<J
    · rw [cappedOfflineChoice,ih h]
      rfl
    · have hEq : J=k := by omega
      subst J
      rw [cappedOfflineChoice,cappedOfflineChoice_empty_of_no_stops A s _ h0,h1]
      rfl

private theorem transcript_prefix_read (A : Offline) (f : PositiveQuery d → Euc d) (ω : Ω)
    {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    A.transcript f ω n (Fin.castLE h i)=A.transcript f ω m i := by
  induction n with
  | zero =>
    have hm : m=0 := by omega
    subst m
    exact Fin.elim0 i
  | succ n ih =>
    by_cases hm : m ≤ n
    · have hEq : Fin.castLE h i=(Fin.castLE hm i).castSucc := Fin.ext rfl
      rw [hEq,A.transcript_succ,Fin.snoc_castSucc,ih hm]
    · have he : m=n+1 := by omega
      subst m
      rfl

theorem cappedOfflineChoice_agrees (A : Offline) (s : Remember)
    (f : PositiveQuery d → Euc d) (J : ℕ) (hH : A.Halts f s.1) (hJ : A.haltTime f s.1 ≤ J)
    (hTr : offlineTranscriptAt s J=A.transcript f s.1 J) :
    cappedOfflineChoice A s (J+1)=some (A.result f s.1) := by
  let k := A.haltTime f s.1
  have hPref (i : ℕ) (hi : i ≤ J) : offlineTranscriptAt s i=A.transcript f s.1 i := by
    funext a
    have h := congrFun hTr (Fin.castLE hi a)
    change s.2 a.val = _
    change s.2 a.val = A.transcript f s.1 J (Fin.castLE hi a) at h
    exact h.trans (transcript_prefix_read A f s.1 hi a)
  have hStop : A.stop k s.1 (offlineTranscriptAt s k)=true := by
    rw [hPref k hJ]
    change A.stopped f s.1 (A.haltTime f s.1)=true
    rw [Algorithm.haltTime,dite_eq_left hH]
    exact Nat.find_spec hH
  have hBefore (i : ℕ) (hi : i<k) : A.stop i s.1 (offlineTranscriptAt s i)=false := by
    rw [hPref i (hi.le.trans hJ)]
    exact ((A.active_iff_lt_haltTime hH i).2 hi) i le_rfl
  rw [cappedOfflineChoice_at_first_stop A s (J+1) k (by omega) hStop hBefore,hPref k hJ]
  rfl

def cappedFirstFresh (A : Offline) (C : Online) (fallback : O) (s : Remember) (ω : Ωf) (J : ℕ) : O :=
  match cappedOfflineChoice A s (J+1) with
  | none => fallback
  | some state =>
    let z := ((s.1,state),ω)
    if C.stop 0 z Fin.elim0 then C.out 0 z Fin.elim0 else fallback

private theorem cappedOfflineChoice_is_none (A : Offline) (s : Remember) (n : ℕ) :
    cappedOfflineChoice A s n=none ↔ ∀ i < n, A.stop i s.1 (offlineTranscriptAt s i)=false := by
  induction n with
  | zero => simp [cappedOfflineChoice]
  | succ n ih =>
    rw [cappedOfflineChoice]
    cases h : cappedOfflineChoice A s n with
    | none =>
      have hp := ih.mp h
      constructor
      · intro H i hi
        by_cases hL : i<n
        · exact hp i hL
        · have hI : i=n := by omega
          subst i
          cases hk : A.stop n s.1 (offlineTranscriptAt s n)
          · rfl
          · simp [hk] at H
      · intro H
        rw [H n (Nat.lt_succ_self _)]
        rfl
    | some t =>
      constructor
      · intro H
        cases H
      · intro hp
        have H := ih.mpr (fun i hi => hp i (hi.trans (Nat.lt_succ_self _)))
        rw [h] at H
        cases H

private theorem measurable_offline_stopped (A : Offline) (n : ℕ) :
    Measurable (fun s : Remember => A.stop n s.1 (offlineTranscriptAt s n)) :=
  (A.measurable_stop n).comp (measurable_fst.prodMk (offlineTranscriptAt_measurable n))

private theorem measurable_offline_out (A : Offline) (n : ℕ) :
    Measurable (fun s : Remember => A.out n s.1 (offlineTranscriptAt s n)) :=
  (A.measurable_out n).comp (measurable_fst.prodMk (offlineTranscriptAt_measurable n))

theorem cappedFirstFresh_measurable (A : Offline) (C : Online) (fallback : O) (J : ℕ) :
    Measurable (fun p : Remember × Ωf => cappedFirstFresh A C fallback p.1 p.2 J) := by
  classical
  let f := fun n (p : Remember × Ωf) =>
    match cappedOfflineChoice A p.1 n with
    | none => fallback
    | some state =>
      let z := ((p.1.1,state),p.2)
      if C.stop 0 z Fin.elim0 then C.out 0 z Fin.elim0 else fallback
  have hf (n : ℕ) : Measurable (f n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      let B := {p : Remember × Ωf | cappedOfflineChoice A p.1 n=none}
      have hB : MeasurableSet B := by
        have he : B=⋂ i : Fin n, {p : Remember × Ωf | A.stop i p.1.1 (offlineTranscriptAt p.1 i)=false} := by
          ext p
          simp only [B,Set.mem_ofPred_eq,cappedOfflineChoice_is_none,Set.mem_iInter]
          exact ⟨fun H i => H i i.isLt,fun H i hi => H ⟨i,hi⟩⟩
        rw [he]
        exact MeasurableSet.iInter (fun i => measurableSet_eq.preimage
          ((measurable_offline_stopped A i).comp measurable_fst))
      let z := fun p : Remember × Ωf => ((p.1.1,A.out n p.1.1 (offlineTranscriptAt p.1 n)),p.2)
      have hz : Measurable z := ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_offline_out A n).comp measurable_fst)).prodMk measurable_snd
      let E := {p : Remember × Ωf | A.stop n p.1.1 (offlineTranscriptAt p.1 n)=true ∧
        C.stop 0 (z p) Fin.elim0=true}
      have hE : MeasurableSet E := (measurableSet_eq.preimage
        ((measurable_offline_stopped A n).comp measurable_fst)).inter
        (measurableSet_eq.preimage ((C.measurable_stop 0).comp (hz.prodMk measurable_const)))
      have hOut : Measurable (fun p : Remember × Ωf => C.out 0 (z p) Fin.elim0) :=
        (C.measurable_out 0).comp (hz.prodMk measurable_const)
      have hm : Measurable (fun p : Remember × Ωf => if p∈B then
          (if p∈E then C.out 0 (z p) Fin.elim0 else fallback) else f n p) :=
        Measurable.ite hB (Measurable.ite hE hOut measurable_const) ih
      convert hm using 1
      funext p
      by_cases h : cappedOfflineChoice A p.1 n=none
      · have hb : p∈B := h
        rw [ite_eq_left hb]
        by_cases h₁ : A.stop n p.1.1 (offlineTranscriptAt p.1 n)=true
        · by_cases h₂ : C.stop 0 (z p) Fin.elim0=true
          · have hEE : p∈E := ⟨h₁,h₂⟩
            rw [ite_eq_left hEE]
            simp [f,cappedOfflineChoice,h,z,h₁,show C.stop 0
              ((p.1.1,A.out n p.1.1 (offlineTranscriptAt p.1 n)),p.2) Fin.elim0=true from h₂]
          · have hEE : p∉E := fun hh => h₂ hh.2
            rw [ite_eq_right hEE]
            simp [f,cappedOfflineChoice,h,h₁,show ¬ C.stop 0
              ((p.1.1,A.out n p.1.1 (offlineTranscriptAt p.1 n)),p.2) Fin.elim0=true from h₂]
        · have hEE : p∉E := fun hh => h₁ hh.1
          rw [ite_eq_right hEE]
          simp [f,cappedOfflineChoice,h,h₁]
      · have hb : p∉B := h
        rw [ite_eq_right hb]
        cases hh : cappedOfflineChoice A p.1 n with
        | none => exact (h hh).elim
        | some t => simp [f,cappedOfflineChoice,hh]
  exact hf (J+1)

theorem cappedFirstFresh_agrees_if_no_fresh_request (A : Offline) (C : Online) (fallback : O)
    (s : Remember) (ω : Ωf) (J : ℕ) (f : PositiveQuery d → Euc d)
    (hH : A.Halts f s.1) (hJ : A.haltTime f s.1 ≤ J)
    (hTr : offlineTranscriptAt s J=A.transcript f s.1 J)
    (hFresh : C.queryCount f ((s.1,A.result f s.1),ω)<1) :
    cappedFirstFresh A C fallback s ω J=C.result f ((s.1,A.result f s.1),ω) := by
  classical
  let z := ((s.1,A.result f s.1),ω)
  have h0 : C.stopped f z 0 = true := by
    by_contra! h
    have hn : C.stopped f z 0=false := Bool.eq_false_of_not_eq_true h
    have hActive : C.Active f z 0 := by
      intro i hi
      exact (Nat.eq_zero_of_le_zero hi).symm ▸ hn
    have hOne : (1:ℝ≥0∞) ≤ C.queryCount f z := by
      unfold Algorithm.queryCount
      have H := ENNReal.le_tsum (f:=fun i => if C.Active f z i then (1:ℝ≥0∞) else 0) 0
      simpa only [ite_eq_left hActive] using H
    exact (not_lt_of_ge hOne) hFresh
  have hC : C.Halts f z := ⟨0,h0⟩
  have hk : C.haltTime f z=0 := by
    unfold Algorithm.haltTime
    rw [dite_eq_left hC]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' hC h0)
  unfold cappedFirstFresh
  rw [cappedOfflineChoice_agrees A s f J hH hJ hTr]
  change (if C.stop 0 z Fin.elim0 then C.out 0 z Fin.elim0 else fallback)=_
  change C.stop 0 z Fin.elim0=true at h0
  rw [h0]
  change (if true = true then C.out 0 z Fin.elim0 else fallback) =
    C.out (C.haltTime f z) z (C.transcript f z (C.haltTime f z))
  rw [hk,Algorithm.transcript_zero]
  rfl

end
end DiffusionLower.Revision20261203
