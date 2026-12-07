import DiffusionLower.Model.Algorithm

/-!
# Measurability of a run

Source: `main_lower.tex`, Section 2.1: "Query points, noise variances, stopping
decisions, and the output are measurable functions of its private randomness
and the preceding responses."

Everything is proved for a measurably indexed *family* of fields `F : ι → Qy → R`,
jointly measurable in the index and the query.  The single-field case is the
constant family over `ι = Unit`, and `lem:reference-mass` needs the family case,
since there the index is the random construction.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower

variable {Ω : Type*} {Qy : Type*} {R : Type*} {O : Type*} {ι : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Qy] [MeasurableSpace R] [MeasurableSpace O]
  [MeasurableSpace ι]

/-- A function selected by a measurable `ℕ`-valued index is measurable. -/
theorem measurable_nat_select {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : α → ℕ} (hN : Measurable N) {g : ℕ → α → β} (hg : ∀ k, Measurable (g k)) :
    Measurable fun a => g (N a) a := by
  intro s hs
  have hset : (fun a => g (N a) a) ⁻¹' s = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ (g k ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ha => ⟨N a, rfl, ha⟩, fun ⟨k, hk, ha⟩ => by rw [hk]; exact ha⟩
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    (hN (measurableSet_singleton k)).inter (hg k hs)

namespace Algorithm

variable (A : Algorithm Ω Qy R O) {F : ι → Qy → R}
  (hF : Measurable fun p : ι × Qy => F p.1 p.2)

include hF

theorem measurable_transcript (n : ℕ) :
    Measurable fun p : ι × Ω => A.transcript (F p.1) p.2 n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hq : Measurable fun p : ι × Ω => A.query n p.2 (A.transcript (F p.1) p.2 n) :=
      (A.measurable_query n).comp (measurable_snd.prodMk ih)
    have hr : Measurable fun p : ι × Ω =>
        F p.1 (A.query n p.2 (A.transcript (F p.1) p.2 n)) :=
      hF.comp (measurable_fst.prodMk hq)
    simp only [transcript_succ]
    refine Measurable.of_eval fun i => ?_
    refine Fin.lastCases ?_ ?_ i
    · simpa using hr
    · intro j; simpa using ih.eval

theorem measurable_nthQuery (n : ℕ) :
    Measurable fun p : ι × Ω => A.nthQuery (F p.1) p.2 n :=
  (A.measurable_query n).comp (measurable_snd.prodMk (A.measurable_transcript hF n))

theorem measurable_stopped (n : ℕ) :
    Measurable fun p : ι × Ω => A.stopped (F p.1) p.2 n :=
  (A.measurable_stop n).comp (measurable_snd.prodMk (A.measurable_transcript hF n))

theorem measurableSet_active (n : ℕ) :
    MeasurableSet {p : ι × Ω | A.Active (F p.1) p.2 n} := by
  have hset : {p : ι × Ω | A.Active (F p.1) p.2 n}
      = ⋂ j : ℕ, ⋂ _ : j ≤ n, {p : ι × Ω | A.stopped (F p.1) p.2 j = false} := by
    ext p; simp [Active, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (A.measurable_stopped hF j) (measurableSet_singleton false)

theorem measurableSet_halts :
    MeasurableSet {p : ι × Ω | A.Halts (F p.1) p.2} := by
  have hset : {p : ι × Ω | A.Halts (F p.1) p.2}
      = ⋃ n : ℕ, {p : ι × Ω | A.stopped (F p.1) p.2 n = true} := by
    ext p; simp [Halts, Set.mem_iUnion]
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    (A.measurable_stopped hF n) (measurableSet_singleton true)

theorem measurable_haltTime :
    Measurable fun p : ι × Ω => A.haltTime (F p.1) p.2 := by
  classical
  have key : ∀ k : ℕ, 0 < k → ∀ p : ι × Ω,
      (A.haltTime (F p.1) p.2 = k ↔
        (A.stopped (F p.1) p.2 k = true ∧ ∀ j < k, A.stopped (F p.1) p.2 j = false)) := by
    intro k hk p
    by_cases hp : A.Halts (F p.1) p.2
    · have hval : A.haltTime (F p.1) p.2 = Nat.find hp := by simp [haltTime, hp]
      rw [hval]
      constructor
      · rintro rfl
        exact ⟨Nat.find_spec hp, fun j hj => by simpa using Nat.find_min hp hj⟩
      · rintro ⟨hstop, hmin⟩
        refine le_antisymm (Nat.find_le hstop) ?_
        by_contra hcon
        have hc := hmin _ (not_le.mp hcon)
        rw [Nat.find_spec hp] at hc
        exact Bool.noConfusion hc
    · have hval : A.haltTime (F p.1) p.2 = 0 := by simp [haltTime, hp]
      have hall : ∀ j, A.stopped (F p.1) p.2 j = false := fun j => by
        have : ¬ (A.stopped (F p.1) p.2 j = true) := fun hc => hp ⟨j, hc⟩
        simpa using this
      rw [hval]
      constructor
      · intro h; omega
      · rintro ⟨hstop, -⟩
        rw [hall k] at hstop
        exact absurd hstop (by simp)
  have zero : ∀ p : ι × Ω, (A.haltTime (F p.1) p.2 = 0 ↔
      (¬ A.Halts (F p.1) p.2 ∨ A.stopped (F p.1) p.2 0 = true)) := by
    intro p
    by_cases hp : A.Halts (F p.1) p.2
    · have hval : A.haltTime (F p.1) p.2 = Nat.find hp := by simp [haltTime, hp]
      rw [hval]
      constructor
      · intro h; exact Or.inr (h ▸ Nat.find_spec hp)
      · rintro (hc | hc)
        · exact absurd hp hc
        · exact Nat.le_zero.mp (Nat.find_le hc)
    · simp [haltTime, hp]
  refine measurable_to_countable' fun k => ?_
  show MeasurableSet {p : ι × Ω | A.haltTime (F p.1) p.2 = k}
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hset : {p : ι × Ω | A.haltTime (F p.1) p.2 = 0}
        = {p : ι × Ω | A.Halts (F p.1) p.2}ᶜ ∪
          {p : ι × Ω | A.stopped (F p.1) p.2 0 = true} := by
      ext p; simpa using zero p
    rw [hset]
    exact ((A.measurableSet_halts hF).compl).union
      ((A.measurable_stopped hF 0) (measurableSet_singleton true))
  · have hset : {p : ι × Ω | A.haltTime (F p.1) p.2 = k}
        = {p : ι × Ω | A.stopped (F p.1) p.2 k = true} ∩
          ⋂ j : ℕ, ⋂ _ : j < k, {p : ι × Ω | A.stopped (F p.1) p.2 j = false} := by
      ext p; simpa [Set.mem_iInter] using key k hkpos p
    rw [hset]
    exact ((A.measurable_stopped hF k) (measurableSet_singleton true)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (A.measurable_stopped hF j) (measurableSet_singleton false))

theorem measurable_result :
    Measurable fun p : ι × Ω => A.result (F p.1) p.2 := by
  exact measurable_nat_select
    (N := fun p : ι × Ω => A.haltTime (F p.1) p.2) (A.measurable_haltTime hF)
    (g := fun (k : ℕ) (q : ι × Ω) => A.out k q.2 (A.transcript (F q.1) q.2 k))
    fun k => (A.measurable_out k).comp (measurable_snd.prodMk (A.measurable_transcript hF k))

/-! ### The single-field case -/

section Single

omit hF

variable {f : Qy → R} (hf : Measurable f)

private theorem measurable_pair : Measurable fun ω : Ω => ((), ω) :=
  measurable_const.prodMk measurable_id

include hf in
private theorem measurable_const_family :
    Measurable fun p : Unit × Qy => (fun _ : Unit => f) p.1 p.2 :=
  hf.comp measurable_snd

include hf

theorem measurable_transcript' (n : ℕ) :
    Measurable fun ω : Ω => A.transcript f ω n :=
  (A.measurable_transcript (F := fun _ : Unit => f) (measurable_const_family hf) n).comp (measurable_pair)

theorem measurable_nthQuery' (n : ℕ) :
    Measurable fun ω : Ω => A.nthQuery f ω n :=
  (A.measurable_nthQuery (F := fun _ : Unit => f) (measurable_const_family hf) n).comp (measurable_pair)

theorem measurableSet_active' (n : ℕ) :
    MeasurableSet {ω : Ω | A.Active f ω n} :=
  (measurable_pair) (A.measurableSet_active (F := fun _ : Unit => f) (measurable_const_family hf) n)

theorem measurableSet_halts' :
    MeasurableSet {ω : Ω | A.Halts f ω} :=
  (measurable_pair) (A.measurableSet_halts (F := fun _ : Unit => f) (measurable_const_family hf))

theorem measurable_result' :
    Measurable fun ω : Ω => A.result f ω :=
  (A.measurable_result (F := fun _ : Unit => f) (measurable_const_family hf)).comp (measurable_pair)

end Single

end Algorithm

end DiffusionLower
