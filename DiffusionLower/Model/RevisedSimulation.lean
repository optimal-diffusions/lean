import DiffusionLower.Model.PositiveQueries

/-!
# One-response simulation preserving the chronological query count

The lifted response may depend on the complete ambient address just asked.
Each ambient request uses exactly one local request and no other oracle.
All equalities are seed-by-seed, including the nonhalting case.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Algorithm
noncomputable section

variable {Ω Q X R Y O Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace X]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace Z]
  (A : Algorithm Ω Q R O) (put : Q × Y → R)

def replay (ω : Ω) : (n : ℕ) → (Fin n → Y) → (Fin n → R)
  | 0, _ => Fin.elim0
  | n+1, h =>
      let a := replay ω n (Fin.init h)
      Fin.snoc a (put (A.query n ω a,h (Fin.last n)))

theorem measurable_replay (hput : Measurable put) (n : ℕ) :
    Measurable (fun p : Ω × (Fin n → Y) => A.replay put p.1 n p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have hinit : Measurable (fun p : Ω × (Fin (n+1) → Y) => Fin.init p.2) := by
        apply Measurable.of_eval
        intro i
        exact (measurable_pi_apply i.castSucc).comp measurable_snd
      have ha := ih.comp (measurable_fst.prodMk hinit)
      have hl := (measurable_pi_apply (Fin.last n)).comp
        (measurable_snd : Measurable (Prod.snd : Ω × (Fin (n+1) → Y) → Fin (n+1) → Y))
      have hq := (A.measurable_query n).comp (measurable_fst.prodMk ha)
      have hb := hput.comp (hq.prodMk hl)
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [replay,Fin.snoc_last,Function.comp_def] using hb
      · simpa only [replay,Fin.snoc_castSucc,Function.comp_def] using (measurable_pi_apply j).comp ha

def simulate (address : Q → X) (ha : Measurable address) (hp : Measurable put)
    (project : O → Z) (hz : Measurable project) : Algorithm Ω X Y Z where
  query n ω h := address (A.query n ω (A.replay put ω n h))
  stop n ω h := A.stop n ω (A.replay put ω n h)
  out n ω h := project (A.out n ω (A.replay put ω n h))
  measurable_query n := ha.comp ((A.measurable_query n).comp
    (measurable_fst.prodMk (A.measurable_replay put hp n)))
  measurable_stop n := (A.measurable_stop n).comp
    (measurable_fst.prodMk (A.measurable_replay put hp n))
  measurable_out n := hz.comp ((A.measurable_out n).comp
    (measurable_fst.prodMk (A.measurable_replay put hp n)))

variable (address : Q → X) (ha : Measurable address) (hp : Measurable put)
  (project : O → Z) (hz : Measurable project) (f : X → Y)

theorem replay_transcript_simulate (ω : Ω) (n : ℕ) :
    A.replay put ω n ((A.simulate put address ha hp project hz).transcript f ω n) =
      A.transcript (fun q => put (q,f (address q))) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let h := (A.simulate put address ha hp project hz).transcript f ω n
      have hh : A.replay put ω n h = A.transcript (fun q => put (q,f (address q))) ω n := ih
      rw [transcript_succ,transcript_succ,replay,Fin.init_snoc,Fin.snoc_last]
      have hq : (A.simulate put address ha hp project hz).query n ω h =
          address (A.query n ω (A.replay put ω n h)) := rfl
      rw [hq,hh]

theorem stopped_simulate (ω : Ω) (n : ℕ) :
    (A.simulate put address ha hp project hz).stopped f ω n =
      A.stopped (fun q => put (q,f (address q))) ω n := by
  unfold stopped
  change A.stop n ω (A.replay put ω n _) = _
  rw [A.replay_transcript_simulate put address ha hp project hz f ω n]

theorem halts_simulate (ω : Ω) :
    (A.simulate put address ha hp project hz).Halts f ω ↔
      A.Halts (fun q => put (q,f (address q))) ω := by
  simp only [Halts, A.stopped_simulate put address ha hp project hz f ω]

theorem expectedCount_simulate (μ : Measure Ω) :
    (A.simulate put address ha hp project hz).expectedCount f μ =
      A.expectedCount (fun q => put (q,f (address q))) μ := by
  unfold expectedCount queryCount
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro n
  have he : (A.simulate put address ha hp project hz).Active f ω n ↔
      A.Active (fun q => put (q,f (address q))) ω n := by
    simp only [Active,A.stopped_simulate put address ha hp project hz f ω]
  by_cases h : (A.simulate put address ha hp project hz).Active f ω n
  · rw [ite_eq_left h, ite_eq_left (he.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (he.2 hh))]

theorem result_simulate (ω : Ω) :
    (A.simulate put address ha hp project hz).result f ω =
      project (A.result (fun q => put (q,f (address q))) ω) := by
  have htime : (A.simulate put address ha hp project hz).haltTime f ω =
      A.haltTime (fun q => put (q,f (address q))) ω := by
    classical
    by_cases h : A.Halts (fun q => put (q,f (address q))) ω
    · have hs := (A.halts_simulate put address ha hp project hz f ω).2 h
      rw [haltTime, dite_eq_left hs, haltTime, dite_eq_left h]
      apply Nat.find_congr'
      intro n
      rw [A.stopped_simulate put address ha hp project hz f ω n]
    · have hs := fun hw => h ((A.halts_simulate put address ha hp project hz f ω).1 hw)
      simp only [haltTime,dite_eq_right h,dite_eq_right hs]
  let n := (A.simulate put address ha hp project hz).haltTime f ω
  change project (A.out n ω
    (A.replay put ω n ((A.simulate put address ha hp project hz).transcript f ω n))) =
    project (A.result (fun q => put (q,f (address q))) ω)
  rw [A.replay_transcript_simulate put address ha hp project hz f ω n]
  dsimp only [n]
  rw [htime]
  rfl

end
end DiffusionLower.Algorithm
