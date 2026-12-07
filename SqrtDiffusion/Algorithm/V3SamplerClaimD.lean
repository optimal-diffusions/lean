import SqrtDiffusion.Algorithm.V3SamplerRun
import SqrtDiffusion.Complexity.V3Count.Main
import SqrtDiffusion.Algorithm.V3GridCountSchedule
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceCompleteness

/-! # Claim D for the concrete sampler: few local steps

`docs/implementation/V3-sampler.md`; `top_down_proof.tex`, Section 7 (`prop:count`) and the proof of `thm:main`.  Before the
first exception, the query count of the recorded run is at most `Q_good = W_0 + 2 A_loc Σ_h 𝓕_h`, where `𝓕_h` counts the
*executed* coarse intervals of length `h` whose starting state fails the virtual certificates; no coarse step of length at most
`2 h_f` is rejected; a budget exhaustion before the first exception forces `Q_good > N`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Complexity.V3Count
  SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.Execution
  SqrtDiffusion.Complexity.V3Mmse

variable {S : DirApproxSchedData} (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

/-- The virtual failures of the executed steps of a history: an executed coarse potential interval whose starting state fails
the virtual certificates `VirtualCerts` (with constant `cv`). -/
def vfRun (cv : ℝ) {n : ℕ} (x : RecHist S n) (p : Σ _ : ℕ, ℕ) : Prop :=
  p ∈ (runOf (S := S) N x).steps ∧
    ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p) ((runOf (S := S) N x).q p).1 cv

/-- `Q_good = W_0 + 2 A_loc Σ_h 𝓕_h` of the executed run. -/
def qgood (cv : ℝ) {n : ℕ} (x : RecHist S n) : ℝ :=
  (Gr S).Qgood S.sched.common.localAllowance (vfRun prior N cv x)


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Aux
-- AUX BEGIN

/-! ### The predictor round at a coarse interval -/

/-- The branches of the predictor and tests round at a valid coarse interval that passes the budget rule. -/
theorem readyG_coarse {a b : Rec S} {sd' : Seeds S}
    (hb : b = readyG S prior score N (readyKey S a) (a.z, sd'))
    (hv : Item.valid S a.cur) (hno : ¬ OutOfBudget S N a.Q) (h0 : a.cur.1 = 0) :
    b.exc = (a.exc || decide ((a.z, sd') ∈ coarseEx S prior score (Item.toCoarse a.cur))) ∧
    (accDec S score (Item.toCoarse a.cur) a.z sd' = true ↔ b.phase = 2) ∧
    (accDec S score (Item.toCoarse a.cur) a.z sd' = false ∧ ¬ Item.refinable S a.cur ↔ b.phase = 3) ∧
    (b.phase = 3 → b.halt = 2) := by
  subst hb
  have h3 : ¬ a.cur.1 = 1 := by omega
  by_cases h4 : accDec S score (Item.toCoarse a.cur) a.z sd' = true
  · simp [readyG, readyKey, hv, hno, h3, h4, Rec.mk, Rec.exc, Rec.phase, Rec.halt]
    congr
  · by_cases h5 : Item.refinable S a.cur
    · simp [readyG, readyKey, hv, hno, h3, h4, h5, Rec.mk, Rec.exc, Rec.phase, Rec.halt]
      congr
    · simp [readyG, readyKey, hv, hno, h3, h4, h5, Rec.mk, Rec.exc, Rec.phase, Rec.halt]
      congr

variable {prior score N}

namespace IsChain

variable {n : ℕ} {r : ℕ → Rec S}

/-- The record after an executed round is the output of the predictor and tests round. -/
theorem ready_eq (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i < n) (hE : Exec (S := S) (N := N) r i) :
    r (i + 1) = readyG S prior score N (readyKey S (r i)) ((r i).z, (r (i + 1)).sd) := by
  rcases step_cases (h.step i h1 hi) with ⟨-, hb⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
  · exact hb
  · exact absurd hE.1 (by omega)
  · exact absurd hE.1 (by omega)
  · exact absurd hE.1 hp

end IsChain

/-! ### The executed rounds of a history -/

section Rounds

variable {n : ℕ} {r : ℕ → Rec S}

theorem mem_coarseRounds {x : RecHist S n} {i : ℕ} :
    i ∈ coarseRounds (S := S) N x ↔
      i < n ∧ Exec (S := S) (N := N) (rr x) i ∧ (rr x i).cur.1 = 0 ∧ (rr x (i + 1)).exc = false := by
  simp [coarseRounds]

theorem mem_bndRounds {x : RecHist S n} {i : ℕ} :
    i ∈ bndRounds (S := S) N x ↔
      i < n ∧ Exec (S := S) (N := N) (rr x) i ∧ (rr x i).cur.1 = 1 ∧ (rr x (i + 1)).exc = false := by
  simp [bndRounds]

theorem not_exec_zero {x : RecHist S n} (h0 : rr x 0 = default) : ¬ Exec (S := S) (N := N) (rr x) 0 := by
  intro h
  have := h.1
  rw [h0] at this
  exact absurd this (by simp [Rec.phase, default, Inhabited.default, Rec.mk])

theorem exec_ge_one {x : RecHist S n} (h0 : rr x 0 = default) {i : ℕ} (h : Exec (S := S) (N := N) (rr x) i) :
    1 ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact absurd h (not_exec_zero h0)
  · exact hi

theorem coarseRounds_inj {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i j : ℕ}
    (hi : i ∈ coarseRounds (S := S) N x) (hj : j ∈ coarseRounds (S := S) N x)
    (hij : Item.toCoarse (rr x i).cur = Item.toCoarse (rr x j).cur) : i = j := by
  rw [mem_coarseRounds] at hi hj
  have hc : (rr x i).cur = (rr x j).cur := by
    rw [← coarse_toCoarse hi.2.2.1, ← coarse_toCoarse hj.2.2.1, hij]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hx.exec_nodup (exec_ge_one h0 hi.2.1) hlt hj.1 hi.2.1 hj.2.1 hc
  · exact hx.exec_nodup (exec_ge_one h0 hj.2.1) hlt hi.1 hj.2.1 hi.2.1 hc.symm

theorem mem_steps_iff {x : RecHist S n} {p : Σ _ : ℕ, ℕ} :
    p ∈ (runOf (S := S) N x).steps ↔ ∃ i ∈ coarseRounds (S := S) N x, Item.toCoarse (rr x i).cur = p := by
  simp [runOf, List.mem_map]

theorem mem_boundary_iff {x : RecHist S n} {b : ℕ} :
    b ∈ (runOf (S := S) N x).boundary ↔ ∃ i ∈ bndRounds (S := S) N x, (rr x i).cur.2.1 = b := by
  simp [runOf, List.mem_map]

/-- The history `(starting point, seeds)` of an executed coarse step. -/
theorem runOf_q {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i : ℕ}
    (hi : i ∈ coarseRounds (S := S) N x) :
    (runOf (S := S) N x).q (Item.toCoarse (rr x i).cur) =
      ((rr x i).z, seedAt S (rr x (i + 1)).sd (Item.toCoarse (rr x i).cur)) := by
  have hex : ∃ j ∈ coarseRounds (S := S) N x, Item.toCoarse (rr x j).cur = Item.toCoarse (rr x i).cur :=
    ⟨i, hi, rfl⟩
  have hc : hex.choose = i :=
    coarseRounds_inj hx h0 hex.choose_spec.1 hi hex.choose_spec.2
  simp only [runOf, hex, ↓reduceDIte, hc]

/-- The seeds `sd'` of the predictor round of an executed coarse step outside the per-step exception. -/
theorem ready_coarse_round {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i : ℕ}
    (hi : i ∈ coarseRounds (S := S) N x) :
    (rr x (i + 1)).exc = ((rr x i).exc || decide (((rr x i).z, (rr x (i + 1)).sd) ∈
      coarseEx S prior score (Item.toCoarse (rr x i).cur))) ∧
    (accDec S score (Item.toCoarse (rr x i).cur) (rr x i).z (rr x (i + 1)).sd = true ↔ (rr x (i + 1)).phase = 2) ∧
    (accDec S score (Item.toCoarse (rr x i).cur) (rr x i).z (rr x (i + 1)).sd = false ∧
      ¬ Item.refinable S (rr x i).cur ↔ (rr x (i + 1)).phase = 3) ∧ ((rr x (i + 1)).phase = 3 → (rr x (i + 1)).halt = 2) := by
  rw [mem_coarseRounds] at hi
  exact readyG_coarse prior score N (hx.ready_eq (exec_ge_one h0 hi.2.1) hi.1 hi.2.1) hi.2.1.2.1
    hi.2.1.2.2 hi.2.2.1

/-- **No source exception in an executed coarse round**: the history of an executed, unflagged coarse step lies outside the
source exception `dirKLSourceException` (replica tolerance `c_rep = KLSchedGuards.dirKLRepConst`), i.e. outside `coarseEx` (the ghost bit of the round is false). -/
theorem noexc_source_of_round {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i : ℕ}
    (hi : i ∈ coarseRounds (S := S) N x) :
    (runOf (S := S) N x).q (Item.toCoarse (rr x i).cur) ∉ dirKLSourceException S
      ((Gr S).mesh (Item.toCoarse (rr x i).cur).1) prior score ((Gr S).start (Item.toCoarse (rr x i).cur))
      KLSchedGuards.dirKLRepConst := by
  rw [runOf_q hx h0 hi]
  have h1 := (ready_coarse_round hx h0 hi).1
  have h2 := (mem_coarseRounds.1 hi).2.2.2
  rw [h2] at h1
  have h3 := of_decide_eq_false (Bool.or_eq_false_iff.1 h1.symm).2
  exact h3


end Rounds

section Valid

variable {n : ℕ}

/-- An executed coarse step is rejected exactly when the next record is not a corrector record. -/
theorem rejected_iff {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i : ℕ}
    (hi : i ∈ coarseRounds (S := S) N x) :
    (runOf (S := S) N x).rejected score (Item.toCoarse (rr x i).cur) ↔ (rr x (i + 1)).phase ≠ 2 := by
  have hmem : Item.toCoarse (rr x i).cur ∈ (runOf (S := S) N x).steps := mem_steps_iff.2 ⟨i, hi, rfl⟩
  have hacc := (ready_coarse_round hx h0 hi).2.1
  unfold V3Run.rejected
  rw [runOf_q hx h0 hi]
  change _ ∧ ¬ accDec S score (Item.toCoarse (rr x i).cur) (rr x i).z (rr x (i + 1)).sd = true ↔ _
  rw [hacc]
  exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩

/-- The parent of a step, if it is a coarse round before the first exception, is an executed rejected step. -/
theorem parent_aux {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) {i : ℕ}
    (hE : Exec (S := S) (N := N) (rr x) i) (hin : i < n) (hc : (rr x i).cur.1 = 0)
    (hexc : (rr x (i + 1)).exc = false) (hph : (rr x (i + 1)).phase ≠ 2) :
    Item.toCoarse (rr x i).cur ∈ (runOf (S := S) N x).steps ∧
      (runOf (S := S) N x).rejected score (Item.toCoarse (rr x i).cur) := by
  have hi : i ∈ coarseRounds (S := S) N x := mem_coarseRounds.2 ⟨hin, hE, hc, hexc⟩
  exact ⟨mem_steps_iff.2 ⟨i, hi, rfl⟩, (rejected_iff hx h0 hi).2 hph⟩

end Valid

section Valid2

variable {n : ℕ}

theorem item_eq_of_bnd {c c' : Item} (hc : Item.valid S c) (hc' : Item.valid S c') (h1 : c.1 = 1) (h1' : c'.1 = 1)
    (h : c.2.1 = c'.2.1) : c = c' := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨a', b', d'⟩ := c'
  simp only at h1 h1' h
  subst h1 h1' h
  rcases hc with ⟨h, -⟩ | ⟨-, -, hd⟩
  · omega
  rcases hc' with ⟨h, -⟩ | ⟨-, -, hd'⟩
  · omega
  simp only at hd hd'
  rw [hd, hd']

/-- **The executed rounds of a chain before the first exception form a valid adaptive history** with respect to the
virtual failures `vfRun` (`rejection_virtual`: `lem:rejection`; `no_reject_below_two_hF`: `lem:last-coarse-acceptance`). -/
theorem valid_runOf {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000)
    {x : RecHist S n} (hx : IsChain prior score N n (rr x)) (h0 : rr x 0 = default) :
    ((runOf (S := S) N x).toHistory score).Valid (Gr S) (vfRun prior N cv x) := by
  have hpot : ∀ p ∈ (runOf (S := S) N x).steps, p ∈ (Gr S).coarse := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_steps_iff.1 hp
    rw [mem_coarseRounds] at hi
    rcases hi.2.1.2.1 with ⟨-, h⟩ | ⟨h1, -⟩
    · exact h
    · omega
  refine ⟨hpot, ?_, ?_, ?_, ?_, fun p hp => hp.1, ?_, ?_⟩
  · -- nodup
    show ((coarseRounds (S := S) N x).map fun i => Item.toCoarse (rr x i).cur).Nodup
    refine List.Nodup.map_on (fun i hi j hj hij => coarseRounds_inj hx h0 hi hj hij) ?_
    exact List.Nodup.filter _ List.nodup_range
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_boundary_iff.1 hb
    rw [mem_bndRounds] at hi
    rcases hi.2.1.2.1 with ⟨h1, -⟩ | ⟨-, h, -⟩
    · omega
    · exact h
  · show ((bndRounds (S := S) N x).map fun i => (rr x i).cur.2.1).Nodup
    refine List.Nodup.map_on (fun i hi j hj hij => ?_) (List.Nodup.filter _ List.nodup_range)
    rw [mem_bndRounds] at hi hj
    have hc := item_eq_of_bnd hi.2.1.2.1 hj.2.1.2.1 hi.2.2.1 hj.2.2.1 hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hx.exec_nodup (exec_ge_one h0 hi.2.1) hlt hj.1 hi.2.1 hj.2.1 hc
    · exact hx.exec_nodup (exec_ge_one h0 hj.2.1) hlt hi.1 hj.2.1 hi.2.1 hc.symm
  · -- the dyadic rule
    intro p hp hp0
    obtain ⟨j, hj, rfl⟩ := mem_steps_iff.1 hp
    have hj' := mem_coarseRounds.1 hj
    obtain ⟨i, hi1, hij, hEi, hcur, hph⟩ := hx.exec_parent (exec_ge_one h0 hj'.2.1) hj'.1 hj'.2.1 hj'.2.2.1 hp0
    have hexc : (rr x (i + 1)).exc = false := by
      by_contra hne
      have := hx.exc_mono (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ j + 1) (by omega : j + 1 ≤ n)
        (by simpa using hne)
      rw [hj'.2.2.2] at this
      exact absurd this (by simp)
    have := parent_aux hx h0 hEi (by omega) (by rw [hcur]; rfl) hexc hph
    rw [hcur] at this
    exact this
  · -- no rejection at `h ≤ 2 h_f`
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_steps_iff.1 hp.1
    by_contra hcon
    have hcon' : (Gr S).mesh (Item.toCoarse (rr x i).cur).1 ≤ 2 * (Gr S).hF := not_lt.mp hcon
    obtain ⟨hF, hhi, hu⟩ := V3GridTime.coarse_hu S (hpot _ hp.1)
    exact hp.2 (lastCoarse_acceptance_approx_source_of_le G prior hF.le hhi hprior score hscore _ _ εsc hass hu GLc hcon' le_rfl _
      (noexc_source_of_round hx h0 hi))
  · -- an executed rejection is a virtual failure
    intro p hp
    refine ⟨hp.1, fun hV => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_steps_iff.1 hp.1
    obtain ⟨hF, hhi, hu⟩ := V3GridTime.coarse_hu S (hpot _ hp.1)
    apply hp.2
    exact rejection_of_virtual_certs_source G prior hF.le hhi hprior score hscore _ _ εsc hass hu hcv0 hcv le_rfl
      ((runOf (S := S) N x).q _) (noexc_source_of_round hx h0 hi) hV

end Valid2

section Halting

variable {n : ℕ}

theorem rr_of_le {x : RecHist S n} {i : ℕ} (h : i ≤ n) : rr x i = x ⟨i, mem_Iic.2 h⟩ := by
  simp [rr, h]

theorem readyG_bnd_phase {a b : Rec S} {sd' : Seeds S}
    (hb : b = readyG S prior score N (readyKey S a) (a.z, sd'))
    (hv : Item.valid S a.cur) (hno : ¬ OutOfBudget S N a.Q) (h1 : a.cur.1 = 1) : b.phase = 2 := by
  subst hb
  simp [readyG, readyKey, hv, hno, h1, Rec.mk, Rec.phase]

/-- The first record with a given non-zero halting code is preceded by an executed predictor round. -/
theorem halt_first {r : ℕ → Rec S} (hr : IsChain prior score N n r) {k : ℕ} (hk : k ≠ 0)
    (h : ∃ i, 1 ≤ i ∧ i ≤ n ∧ (r i).halt = k) :
    ∃ j, 1 ≤ j ∧ j < n ∧ (r j).halt ≠ k ∧ (r (j + 1)).halt = k ∧ (r j).phase = 1 ∧ Item.valid S (r j).cur := by
  classical
  let i0 := Nat.find h
  have hi0 : 1 ≤ i0 ∧ i0 ≤ n ∧ (r i0).halt = k := Nat.find_spec h
  have hmin : ∀ m, m < i0 → ¬ (1 ≤ m ∧ m ≤ n ∧ (r m).halt = k) := fun m hm => Nat.find_min h hm
  have hne1 : i0 ≠ 1 := by
    intro h1
    have : (r 1).halt = 0 := by rw [hr.init]; rfl
    rw [h1] at hi0
    omega
  obtain ⟨j, hj⟩ : ∃ j, i0 = j + 1 := ⟨i0 - 1, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hjn : j < n := by omega
  have hjk : (r j).halt ≠ k := fun h' => hmin j (by omega) ⟨hj1, by omega, h'⟩
  rw [hj] at hi0
  refine ⟨j, hj1, hjn, hjk, hi0.2.2, ?_⟩
  have hI := hr.inv_all hj1 (by omega)
  have hnext : (r (j + 1)).halt = k := hi0.2.2
  rcases step_cases (hr.step j hj1 hjn) with ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, hb⟩ | ⟨hp, -, -, hb⟩
  · exact ⟨hp, hI.2.2.1 (by omega)⟩
  · exfalso
    rw [hb, (corr_fields' (r j) (r (j + 1)).z).2.1] at hnext
    exact hjk hnext
  · exfalso
    rw [hb, (halt_fields (r j) (r (j + 1)).z).2.2.1] at hnext
    exact hjk hnext
  · exfalso
    rw [hb] at hnext
    exact hjk hnext

end Halting

section Halting2

variable {n : ℕ} {r : ℕ → Rec S}

theorem step_ready {hr : IsChain prior score N n r} {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hph : (r j).phase = 1) :
    r (j + 1) = readyG S prior score N (readyKey S (r j)) ((r j).z, (r (j + 1)).sd) := by
  rcases step_cases (hr.step j hj1 hjn) with ⟨-, hb⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
  · exact hb
  · omega
  · omega
  · omega

/-- The round that sets the halting code `2`: a coarse step at a non-refinable interval is rejected. -/
theorem rej_round (hr : IsChain prior score N n r) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hph : (r j).phase = 1)
    (hne : (r j).halt ≠ 2) (hnext : (r (j + 1)).halt = 2) :
    Exec (S := S) (N := N) r j ∧ (r j).cur.1 = 0 ∧ (r (j + 1)).phase = 3 := by
  have hb := step_ready (hr := hr) hj1 hjn hph
  rcases ready_cases (r j) (r (j + 1)).sd hb with ⟨-, -, -, -, h, -⟩ | ⟨-, -, -, -, -, h, -⟩ |
    ⟨-, -, -, -, -, h, -⟩ | ⟨-, -, -, -, -, -, -, h, -⟩ | ⟨hv, ho, hp3, -⟩
  · exact absurd (h.symm.trans hnext) hne
  · omega
  · exact absurd (h.symm.trans hnext) hne
  · exact absurd (h.symm.trans hnext) hne
  · refine ⟨⟨hph, hv, ho⟩, ?_, hp3⟩
    by_contra hc
    have h1 : (r j).cur.1 = 1 := by
      rcases Item.valid_cases S hv with h | h
      · exact absurd h hc
      · exact h
    have := readyG_bnd_phase hb hv ho h1
    omega

/-- The round that sets the halting code `1`: the budget rule fails at a valid interval. -/
theorem exh_round (hr : IsChain prior score N n r) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hph : (r j).phase = 1)
    (hne : (r j).halt ≠ 1) (hnext : (r (j + 1)).halt = 1) :
    Item.valid S (r j).cur ∧ OutOfBudget S N (r j).Q := by
  have hb := step_ready (hr := hr) hj1 hjn hph
  rcases ready_cases (r j) (r (j + 1)).sd hb with ⟨-, -, -, -, h, -⟩ | ⟨hv, ho, -⟩ |
    ⟨-, -, -, -, -, h, -⟩ | ⟨-, -, -, -, -, -, -, h, -⟩ | ⟨-, -, -, -, -, h, -⟩
  · exact absurd (h.symm.trans hnext) hne
  · exact ⟨hv, ho⟩
  · exact absurd (h.symm.trans hnext) hne
  · exact absurd (h.symm.trans hnext) hne
  · omega

end Halting2

section RejExc

variable {n : ℕ}

/-- A rejection of a coarse step at a non-refinable interval (length at most `2 h_f`) occurs only in the per-step
exception (`lem:last-coarse-acceptance`): the exception bit is set by that round. -/
theorem exc_of_rejection {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {r : ℕ → Rec S} (hr : IsChain prior score N n r) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hph : (r j).phase = 1)
    (hne : (r j).halt ≠ 2) (hnext : (r (j + 1)).halt = 2) : (r (j + 1)).exc = true := by
  obtain ⟨hE, hc, hph3⟩ := rej_round hr hj1 hjn hph hne hnext
  have hb := step_ready (hr := hr) hj1 hjn hph
  obtain ⟨hexc, -, hrej, -⟩ := readyG_coarse prior score N hb hE.2.1 hE.2.2 hc
  obtain ⟨hacc, hnref⟩ := hrej.2 hph3
  by_contra hfalse
  have hfalse' : (r (j + 1)).exc = false := by simpa using hfalse
  rw [hfalse'] at hexc
  have hd := of_decide_eq_false (Bool.or_eq_false_iff.1 hexc.symm).2
  have hcoarse : Item.toCoarse (r j).cur ∈ (Gr S).coarse := by
    rcases hE.2.1 with ⟨-, h⟩ | ⟨h1, -⟩
    · exact h
    · omega
  obtain ⟨hF, hhi, hu⟩ := V3GridTime.coarse_hu S hcoarse
  have hle : (Gr S).mesh (Item.toCoarse (r j).cur).1 ≤ 2 * (Gr S).hF := not_lt.1 hnref
  have hacc' := lastCoarse_acceptance_approx_source_of_le G prior hF.le hhi hprior score hscore _ _ εsc hass hu GLc hle le_rfl
    (((r j).z, seedAt S (r (j + 1)).sd (Item.toCoarse (r j).cur)))
    hd
  have : accDec S score (Item.toCoarse (r j).cur) (r j).z (r (j + 1)).sd = true := hacc'
  rw [this] at hacc
  exact absurd hacc (by simp)

end RejExc

/-- A canonical choice of an element satisfying a predicate on `ℕ`. -/
def pick (P : ℕ → Prop) : ℕ := if h : ∃ i, P i then h.choose else 0

theorem pick_spec {P : ℕ → Prop} (h : ∃ i, P i) : P (pick P) := by
  unfold pick; simp only [h, ↓reduceDIte]; exact h.choose_spec

theorem measurableSet_pick {α : Type*} [MeasurableSpace α] (n : ℕ) (Pr : α → ℕ → Prop)
    (hPr : ∀ i, MeasurableSet {x | Pr x i}) (hsub : ∀ x i, Pr x i → i < n) (j : ℕ) :
    MeasurableSet {x | (∃ i, Pr x i) ∧ pick (Pr x) = j} := by
  have hE : ∀ T : Finset ℕ, MeasurableSet {x | ∀ i ∈ range n, (Pr x i ↔ i ∈ T)} := by
    intro T
    have : {x | ∀ i ∈ range n, (Pr x i ↔ i ∈ T)} = ⋂ i ∈ range n, {x | (Pr x i ↔ i ∈ T)} := by
      ext x; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun i _ => ?_
    by_cases hi : i ∈ T
    · have : {x | (Pr x i ↔ i ∈ T)} = {x | Pr x i} := by ext x; simp [hi]
      rw [this]; exact hPr i
    · have : {x | (Pr x i ↔ i ∈ T)} = {x | Pr x i}ᶜ := by ext x; simp [hi]
      rw [this]; exact (hPr i).compl
  have key : {x | (∃ i, Pr x i) ∧ pick (Pr x) = j} =
      ⋃ T ∈ (range n).powerset.filter (fun T : Finset ℕ => T.Nonempty ∧ pick (fun i => i ∈ T) = j),
        {x | ∀ i ∈ range n, (Pr x i ↔ i ∈ T)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    constructor
    · rintro ⟨hex, hj⟩
      refine ⟨(range n).filter (fun i => Pr x i), ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
      · obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.2 ⟨mem_range.2 (hsub x i hi), hi⟩⟩
      · have : (fun i => i ∈ (range n).filter (fun i => Pr x i)) = Pr x := by
          funext i
          apply propext
          constructor
          · intro h; exact (Finset.mem_filter.1 h).2
          · intro h; exact Finset.mem_filter.2 ⟨mem_range.2 (hsub x i h), h⟩
        rw [this]; exact hj
      · intro i hi
        simp [hi]
    · rintro ⟨T, ⟨hT, hne, hj⟩, hx⟩
      have : Pr x = fun i => i ∈ T := by
        funext i
        apply propext
        by_cases hi : i < n
        · exact hx i (mem_range.2 hi)
        · constructor
          · intro h; exact absurd (hsub x i h) hi
          · intro h; exact absurd (mem_range.1 (hT h)) hi
      rw [this]
      exact ⟨hne, hj⟩
  rw [key]
  exact Finset.measurableSet_biUnion _ fun T _ => hE T


section Meas

variable {n : ℕ}

theorem measurable_rr (i : ℕ) : Measurable (fun x : RecHist S n => rr x i) := by
  unfold rr
  by_cases h : i ≤ n
  · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]; exact measurable_const

/-- The countable data of a record used by the events of the run. -/
def ckey (r : Rec S) : ℕ × Item × ℕ × Bool := (r.phase, r.cur, r.Q, r.exc)

theorem measurable_ckey : Measurable (ckey (S := S)) := by
  unfold ckey; fun_prop

theorem measurableSet_of_ckey (i j : ℕ)
    (P : (ℕ × Item × ℕ × Bool) → (ℕ × Item × ℕ × Bool) → Prop) :
    MeasurableSet {x : RecHist S n | P (ckey (rr x i)) (ckey (rr x j))} := by
  have hm : Measurable (fun x : RecHist S n => (ckey (rr x i), ckey (rr x j))) :=
    ((measurable_ckey).comp (measurable_rr i)).prodMk ((measurable_ckey).comp (measurable_rr j))
  exact hm ((Set.to_countable {q : (ℕ × Item × ℕ × Bool) × (ℕ × Item × ℕ × Bool) | P q.1 q.2}).measurableSet)

theorem measurableSet_predp (p : Σ _ : ℕ, ℕ) (i : ℕ) :
    MeasurableSet {x : RecHist S n | i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p} := by
  have h := measurableSet_of_ckey (S := S) (n := n) i (i + 1)
    (fun a b => i < n ∧ (a.1 = 1 ∧ Item.valid S a.2.1 ∧ ¬ OutOfBudget S N a.2.2.1) ∧ a.2.1.1 = 0 ∧
      b.2.2.2 = false ∧ Item.toCoarse a.2.1 = p)
  convert h using 2
  ext x
  simp [mem_coarseRounds, ckey, and_assoc, Exec]

end Meas


section MeasVf

variable {n : ℕ}

theorem q_fst_eq {x : RecHist S n} {p : Σ _ : ℕ, ℕ}
    (hex : ∃ i, i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p) :
    ((runOf (S := S) N x).q p).1 =
      (rr x (pick (fun i => i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p))).z := by
  simp only [runOf, pick, hex, ↓reduceDIte]

theorem vfRun_iff {cv : ℝ} {x : RecHist S n} {p : Σ _ : ℕ, ℕ} :
    vfRun prior N cv x p ↔
      (∃ i, i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p) ∧
        ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p)
          (rr x (pick (fun i => i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p))).z cv := by
  unfold vfRun
  rw [mem_steps_iff]
  constructor
  · rintro ⟨hex, hV⟩
    exact ⟨hex, by rwa [q_fst_eq hex] at hV⟩
  · rintro ⟨hex, hV⟩
    exact ⟨hex, by rwa [q_fst_eq hex]⟩

/-- **The virtual failure of a coarse potential interval is a measurable event of the history.** -/
theorem measurableSet_vfRun (cv : ℝ) (p : Σ _ : ℕ, ℕ) :
    MeasurableSet {x : RecHist S n | vfRun prior N cv x p} := by
  set Pr : RecHist S n → ℕ → Prop :=
    fun x i => i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p with hPr
  have hsub : ∀ x i, Pr x i → i < n := fun x i h => (mem_coarseRounds.1 h.1).1
  have hB : MeasurableSet {z : Pt S | ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p) z cv} :=
    (measurableSet_virtualCerts (S := S) (prior := prior) _ cv _).compl
  have key : {x : RecHist S n | vfRun prior N cv x p} = ⋃ j ∈ range n,
      ({x | (∃ i, Pr x i) ∧ pick (Pr x) = j} ∩
        {x | (rr x j).z ∈ {z : Pt S | ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p) z cv}}) := by
    ext x
    simp only [Set.mem_ofPred_eq, vfRun_iff, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨hex, hV⟩
      exact ⟨pick (Pr x), mem_range.2 (hsub x _ (pick_spec hex)), ⟨hex, rfl⟩, hV⟩
    · rintro ⟨j, hj, ⟨hex, hjj⟩, hV⟩
      refine ⟨hex, ?_⟩
      rw [hjj]
      exact hV
  rw [key]
  refine Finset.measurableSet_biUnion _ fun j _ => ?_
  refine (measurableSet_pick n Pr (fun i => measurableSet_predp (N := N) p i) hsub j).inter ?_
  exact ((measurable_recz S).comp (measurable_rr j)) hB

theorem measurable_qgood_aux (cv : ℝ) :
    Measurable (fun x : RecHist S n => (Gr S).Qgood S.sched.common.localAllowance (vfRun prior N cv x)) := by
  have hm := measurableSet_vfRun (prior := prior) (n := n) (N := N) cv
  have h : (fun x : RecHist S n => (Gr S).Qgood S.sched.common.localAllowance (vfRun prior N cv x)) =
      fun x => (Gr S).W0 S.sched.common.localAllowance +
        2 * S.sched.common.localAllowance * (Gr S).failTotalRV (vfRun prior N cv) x := by
    funext x
    have := (Gr S).Qgood_sub_W0 (vfRun prior N cv) S.sched.common.localAllowance x
    linarith
  rw [h]
  refine measurable_const.add (measurable_const.mul ?_)
  have : (Gr S).failTotalRV (vfRun (n := n) prior N cv) =
      fun x : RecHist S n => ∑ i ∈ range (Gr S).fineDepth, (Gr S).failRV (vfRun (n := n) prior N cv) i x := by
    funext x; exact (Gr S).failTotalRV_eq _ x
  rw [this]
  exact Finset.measurable_sum _ fun i _ => (Gr S).measurable_failRV _ hm i

end MeasVf

section Extend

variable {G : V3Grid} {vf : (Σ _ : ℕ, ℕ) → Prop}

/-- Adding one more executed coarse step (whose parent is an executed rejected step) to a valid history. -/
theorem valid_extend_coarse {H : V3AdaptiveHistory} (hV : H.Valid G vf) {pj : Σ _ : ℕ, ℕ} (hpot : pj ∈ G.coarse)
    (hnot : pj ∉ H.coarseSteps) (hpar : 0 < pj.1 → V3Grid.parent pj ∈ H.coarseSteps ∧ H.rejected (V3Grid.parent pj)) :
    ({ H with coarseSteps := H.coarseSteps ++ [pj] } : V3AdaptiveHistory).Valid G vf := by
  refine ⟨?_, ?_, hV.boundary_potential, hV.boundary_nodup, ?_, ?_, hV.no_reject_below_two_hF,
    hV.rejection_virtual⟩
  · intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact hV.steps_potential p h
    · rw [List.mem_singleton.1 h]; exact hpot
  · show (H.coarseSteps ++ [pj]).Nodup
    rw [List.nodup_append]
    exact ⟨hV.steps_nodup, List.nodup_singleton _, by
      intro a ha b hb' hab
      rw [List.mem_singleton.1 hb'] at hab
      exact hnot (hab ▸ ha)⟩
  · intro p hp hp0
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨h1, h2⟩ := hV.parent_rejected p h hp0
      exact ⟨List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.1 h] at hp0 ⊢
      obtain ⟨h1, h2⟩ := hpar hp0
      exact ⟨List.mem_append_left _ h1, h2⟩
  · intro p hp
    exact List.mem_append_left _ (hV.rejected_executed p hp)

/-- Adding one more executed boundary step to a valid history. -/
theorem valid_extend_boundary {H : V3AdaptiveHistory} (hV : H.Valid G vf) {b : ℕ} (hb : b < G.boundaryCount)
    (hnot : b ∉ H.boundarySteps) :
    ({ H with boundarySteps := H.boundarySteps ++ [b] } : V3AdaptiveHistory).Valid G vf := by
  refine ⟨hV.steps_potential, hV.steps_nodup, ?_, ?_, hV.parent_rejected, hV.rejected_executed,
    hV.no_reject_below_two_hF, hV.rejection_virtual⟩
  · intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact hV.boundary_potential c h
    · rw [List.mem_singleton.1 h]; exact hb
  · show (H.boundarySteps ++ [b]).Nodup
    rw [List.nodup_append]
    exact ⟨hV.boundary_nodup, List.nodup_singleton _, by
      intro a ha b hb' hab
      rw [List.mem_singleton.1 hb'] at hab
      exact hnot (hab ▸ ha)⟩

end Extend

section Exh

variable {n : ℕ}

/-- No predictor round is executed after the budget is exhausted. -/
theorem exec_lt_of_halt {r : ℕ → Rec S} (hr : IsChain prior score N n r) {j : ℕ} (hj1 : 1 ≤ j)
    (hOOB : OutOfBudget S N (r j).Q) (hnext : (r (j + 1)).halt = 1) {i : ℕ} (hin : i ≤ n)
    (hE : Exec (S := S) (N := N) r i) : i < j := by
  by_contra hij
  rcases Nat.eq_or_lt_of_le (not_lt.1 hij) with h | h
  · subst h; exact hE.2.2 hOOB
  · have h1 := hr.halt_mono (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ i) hin (by omega)
    have hI := hr.inv_all (by omega : 1 ≤ i) hin
    have := hI.2.2.2 (by have := hE.1; omega)
    omega

theorem cur_ne_of_exec_lt {r : ℕ → Rec S} (hr : IsChain prior score N n r) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hjn : j ≤ n) (hEi : Exec (S := S) (N := N) r i) (hpj : (r j).phase = 1) : (r i).cur ≠ (r j).cur := by
  intro heq
  have := hr.pot_lt hi1 hij hjn hEi.1
  rw [pot_one hEi.1, pot_one hpj, heq] at this
  omega

/-- The reservations counted by the budget rule are at most the executed steps of the run. -/
theorem Q_le_reservations {x : RecHist S n} (hx : IsChain prior score N n (rr x))
    (hexc : ∀ i ≤ n, (rr x i).exc = false) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (rr x j).Q ≤ ((runOf (S := S) N x).toHistory score).reservations := by
  rw [hx.Q_eq hj1 hjn]
  have hsub : (Finset.Ico 1 j).filter (fun i => Exec (S := S) (N := N) (rr x) i) ⊆
      (coarseRounds (S := S) N x).toFinset ∪ (bndRounds (S := S) N x).toFinset := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, mem_coarseRounds, mem_bndRounds]
    have hv := hi.2.2.1
    have he := hexc (i + 1) (by omega)
    rcases Item.valid_cases S hv with h | h
    · exact Or.inl ⟨by omega, hi.2, h, he⟩
    · exact Or.inr ⟨by omega, hi.2, h, he⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := List.toFinset_card_le (coarseRounds (S := S) N x)
  have h2 := List.toFinset_card_le (bndRounds (S := S) N x)
  simp only [V3AdaptiveHistory.reservations, V3Run.toHistory, runOf, List.length_map]
  omega

end Exh

-- AUX END
end Aux

theorem measurable_qgood (cv : ℝ) : Measurable (qgood prior N cv (S := S) (n := nMax S)) :=
  measurable_qgood_aux (prior := prior) (N := N) cv

/-- No rejection of a coarse step of length at most `2 h_f` happens before the first exception
(`lem:last-coarse-acceptance`, `lastCoarse_acceptance_approx_ms`).  The hypothesis `h0 : rr x 0 = default` (the dummy record
`0`, which `IsChain` does not constrain) holds almost surely (`ae_rr_zero`). -/
theorem rej_sub_concrete {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    (x : RecHist S (nMax S)) (hx : IsChain prior score N (nMax S) (rr x)) (h0 : rr x 0 = default) :
    x ∈ RejSet (nMax S) → x ∈ ExcSet (nMax S) := by
  rintro ⟨i, hi, hh⟩
  rw [← rr_of_le (x := x) hi] at hh
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [h0] at hh
      exact absurd hh (by simp [Rec.halt, default, Inhabited.default, Rec.mk])
    · exact h
  obtain ⟨j, hj1, hjn, hne, hnext, hph, -⟩ := halt_first hx (k := 2) (by norm_num) ⟨i, hi1, hi, hh⟩
  have := exc_of_rejection G GLc hprior hscore hass hx hj1 hjn hph hne hnext
  exact ⟨j + 1, hjn, by rw [← rr_of_le (x := x) hjn]; exact this⟩

/-- A budget exhaustion before the first exception forces `Q_good > N` (the run would have reserved more than `N`).  `h0 : rr x 0 = default` holds almost surely (`ae_rr_zero`). -/
theorem exh_sub_concrete {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000)
    (x : RecHist S (nMax S)) (hx : IsChain prior score N (nMax S) (rr x)) (h0 : rr x 0 = default) :
    x ∈ ExhSet (nMax S) → x ∉ ExcSet (nMax S) → (N : ℝ) < qgood prior N cv x := by
  rintro ⟨i, hi, hh⟩ hnot
  rw [← rr_of_le (x := x) hi] at hh
  have hexc : ∀ i ≤ nMax S, (rr x i).exc = false := by
    intro i hi
    by_contra hne
    exact hnot ⟨i, hi, by rw [← rr_of_le (x := x) hi]; simpa using hne⟩
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [h0] at hh
      exact absurd hh (by simp [Rec.halt, default, Inhabited.default, Rec.mk])
    · exact h
  obtain ⟨j, hj1, hjn, hne, hnext, hph, hv⟩ := halt_first hx (k := 1) one_ne_zero ⟨i, hi1, hi, hh⟩
  obtain ⟨-, hOOB⟩ := exh_round hx hj1 hjn hph hne hnext
  have hV := valid_runOf G GLc hprior hscore hass hcv0 hcv hx h0
  have hlt : ∀ i, i < nMax S → Exec (S := S) (N := N) (rr x) i → i < j :=
    fun i hin hE => exec_lt_of_halt hx hj1 hOOB hnext hin.le hE
  obtain ⟨H', hV', hres⟩ : ∃ H' : V3AdaptiveHistory, H'.Valid (Gr S) (vfRun prior N cv x) ∧
      H'.reservations = ((runOf (S := S) N x).toHistory score).reservations + 1 := by
    by_cases hc : (rr x j).cur.1 = 0
    · have hpot : Item.toCoarse (rr x j).cur ∈ (Gr S).coarse := by
        rcases hv with ⟨-, h⟩ | ⟨h1, -⟩
        · exact h
        · omega
      refine ⟨{ ((runOf (S := S) N x).toHistory score) with
        coarseSteps := (runOf (S := S) N x).steps ++ [Item.toCoarse (rr x j).cur] },
        valid_extend_coarse hV hpot ?_ ?_, by simp [V3AdaptiveHistory.reservations, V3Run.toHistory]; ring⟩
      · intro hmem
        obtain ⟨i, hi, hcur⟩ := mem_steps_iff.1 hmem
        have hi' := mem_coarseRounds.1 hi
        have hceq : (rr x i).cur = (rr x j).cur := by
          rw [← coarse_toCoarse hi'.2.2.1, ← coarse_toCoarse hc, hcur]
        exact cur_ne_of_exec_lt hx (exec_ge_one h0 hi'.2.1) (hlt i hi'.1 hi'.2.1) hjn.le hi'.2.1 hph hceq
      · intro hp0
        obtain ⟨i, hi1, hij, hEi, hcur, hph'⟩ := hx.anc_inv hj1 hjn.le (by omega) hc
          ((rr x j).cur.2.1 - 1) (by have : 0 < (rr x j).cur.2.1 := hp0; omega)
        have := parent_aux hx h0 hEi (by omega) (by rw [hcur]; rfl) (hexc (i + 1) (by omega)) hph'
        rw [hcur] at this
        rw [Item.parent_eq_anc _ hp0]
        exact this
    · have h1 : (rr x j).cur.1 = 1 := by
        rcases Item.valid_cases S hv with h | h
        · exact absurd h hc
        · exact h
      have hb : (rr x j).cur.2.1 < (Gr S).boundaryCount := by
        rcases hv with ⟨h, -⟩ | ⟨-, h, -⟩
        · omega
        · exact h
      refine ⟨{ ((runOf (S := S) N x).toHistory score) with
        boundarySteps := (runOf (S := S) N x).boundary ++ [(rr x j).cur.2.1] },
        valid_extend_boundary hV hb ?_, by simp [V3AdaptiveHistory.reservations, V3Run.toHistory]; ring⟩
      intro hmem
      obtain ⟨i, hi, hcur⟩ := mem_boundary_iff.1 hmem
      have hi' := mem_bndRounds.1 hi
      have hceq : (rr x i).cur = (rr x j).cur :=
        item_eq_of_bnd hi'.2.1.2.1 hv hi'.2.2.1 h1 hcur
      exact cur_ne_of_exec_lt hx (exec_ge_one h0 hi'.2.1) (hlt i hi'.1 hi'.2.1) hjn.le hi'.2.1 hph hceq
  have hQ := Q_le_reservations (S := S) (score := score) (N := N) hx hexc hj1 hjn.le
  have hA := S.sched.common.localAllowance_pos
  have hcount := V3Grid.queryCount_le_Qgood hV' hA.le
  have hOOB' : (N : ℝ) < S.sched.common.localAllowance * (((rr x j).Q : ℝ) + 1) := hOOB
  have hQ' : (((rr x j).Q : ℝ) + 1) ≤ (H'.reservations : ℝ) := by
    rw [hres]; push_cast
    have : ((rr x j).Q : ℝ) ≤ (((runOf (S := S) N x).toHistory score).reservations : ℝ) := by exact_mod_cast hQ
    linarith
  calc (N : ℝ) < S.sched.common.localAllowance * (((rr x j).Q : ℝ) + 1) := hOOB'
    _ ≤ S.sched.common.localAllowance * (H'.reservations : ℝ) := mul_le_mul_of_nonneg_left hQ' hA.le
    _ = H'.queryCount S.sched.common.localAllowance := rfl
    _ ≤ qgood prior N cv x := hcount

section Aux2
-- AUX2 BEGIN

theorem ae_rr_zero : ∀ᵐ x ∂(compLaw prior score N tf Kc), rr x 0 = default := by
  have h := finiteHistoryLaw_map_frestrictLe₂ (X := fun _ : ℕ => Rec S) (mu0 S)
    (kap S prior score N tf Kc true) (Nat.zero_le (nMax S))
  have hae : ∀ᵐ y ∂(finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) 0),
      y = (fun _ => default) := by
    rw [finiteHistoryLaw_zero, mu0]
    rw [ae_dirac_eq (fun _ : Iic 0 => (default : Rec S))]
    exact Filter.eventually_pure.2 rfl
  rw [← h] at hae
  have := ae_of_ae_map (measurable_frestrictLe₂ (Nat.zero_le (nMax S))).aemeasurable hae
  filter_upwards [this] with x hx
  have := congrFun hx ⟨0, mem_Iic.2 le_rfl⟩
  simpa [rr, frestrictLe₂] using this

/-- **The probability that an interval is executed with a starting point that fails a measurable test** is at most the
probability of the test under `q_s` (`eq:restricted-start`, `AdaptiveChain.restricted_start`, every interval is executed
at most once). -/
theorem prob_vfRun_le (cv : ℝ) {p : Σ _ : ℕ, ℕ} (hp : p ∈ (Gr S).coarse) :
    (compLaw prior score N tf Kc) {x | vfRun prior N cv x p} ≤
      (Channel.outputLaw prior ((Gr S).start p))
        {z | ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p) z cv} := by
  set C := compChainN prior score N tf Kc with hC
  set Bc := {z : Pt S | ¬ VirtualCerts S ((Gr S).mesh p.1) prior ((Gr S).start p) z cv} with hBc
  have hBm : MeasurableSet Bc := (measurableSet_virtualCerts (S := S) (prior := prior) _ cv _).compl
  set c : Item := Item.coarse p with hcdef
  set ρ : (i : ℕ) → Set (RecHist S i) := fun i => {y | ReadyAt (S := S) N c i y} with hρdef
  have hcv : Item.valid S c := Or.inl ⟨rfl, hp⟩
  have hρm : ∀ i, MeasurableSet (ρ i) := by
    intro i
    exact (measurable_ckey.comp (measurable_lastRec (S := S) i))
      ((Set.to_countable {k : ℕ × Item × ℕ × Bool | 1 ≤ i ∧ k.1 = 1 ∧ k.2.1 = c ∧ Item.valid S c ∧
        ¬ OutOfBudget S N k.2.2.1}).measurableSet)
  have hρ0 : ρ 0 = ∅ := by
    ext y
    simp [ρ, ReadyAt]
  have hρt : ∀ i y, y ∈ ρ i → C.time i y = (Gr S).start p := by
    intro i y hy
    obtain ⟨-, hph, hcur, hv, -⟩ := hy
    show (lastRec i y).time = _
    unfold Rec.time
    simp only [hph, true_or, ↓reduceIte, hcur]
    have hc0 : c.1 = 0 := rfl
    simp only [Item.start, hv, hc0, ↓reduceIte]
    rfl
  have hrs := C.restricted_start (by unfold nMax; omega) ((Gr S).uMin_le_start p) ((Gr S).start_lt_uMax hp).le ρ hρm
    hρ0 hρt
  have hEm : ∀ j : ℕ, MeasurableSet (firstOcc ρ j ∩ (C.state j) ⁻¹' Bc) := fun j =>
    (measurableSet_firstOcc ρ hρm j).inter (C.measurable_state j hBm)
  have hsub : {x : RecHist S (nMax S) | vfRun prior N cv x p} ≤ᵐ[compLaw prior score N tf Kc]
      ⋃ j : Fin (nMax S), (frestrictLe₂ (π := fun _ : ℕ => Rec S) (le_of_lt j.2)) ⁻¹'
        (firstOcc ρ j ∩ (C.state j) ⁻¹' Bc) := by
    filter_upwards [ae_isChain prior score N tf Kc, ae_rr_zero prior score N tf Kc] with x hx h0 hvf
    obtain ⟨hex, hV⟩ := vfRun_iff.1 hvf
    have hjm := pick_spec hex
    set j := pick (fun i => i ∈ coarseRounds (S := S) N x ∧ Item.toCoarse (rr x i).cur = p) with hj
    have hj' := mem_coarseRounds.1 hjm.1
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
    have hcur : (rr x j).cur = c := by
      rw [← coarse_toCoarse hj'.2.2.1, hjm.2]
    have hlast : ∀ j' (hj'' : j' ≤ nMax S), lastRec j' (frestrictLe₂ (π := fun _ : ℕ => Rec S) hj'' x) = rr x j' :=
      fun j' hj'' => lastRec_restrict hj'' x
    refine ⟨⟨j, hj'.1⟩, ⟨?_, ?_⟩, ?_⟩
    · -- the round `j` executes `c`
      show ReadyAt (S := S) N c j _
      refine ⟨exec_ge_one h0 hj'.2.1, ?_, ?_, hcv, ?_⟩
      · rw [hlast]; exact hj'.2.1.1
      · rw [hlast]; exact hcur
      · rw [hlast]; exact hj'.2.1.2.2
    · -- and no earlier round does
      rintro ⟨j', hjj', h1', hmem⟩
      have hl : lastRec j' (frestrictLe₂ (π := fun _ : ℕ => Rec S) hjj'.le
          (frestrictLe₂ (π := fun _ : ℕ => Rec S) (le_of_lt hj'.1) x)) = rr x j' :=
        lastRec_restrict (hjj'.le.trans hj'.1.le) x
      obtain ⟨-, hph, hcur', hv, hno⟩ := hmem
      rw [hl] at hph hcur' hno
      exact hx.exec_nodup h1' hjj' hj'.1 ⟨hph, hcur' ▸ hv, hno⟩ hj'.2.1 (hcur'.trans hcur.symm)
    · show (lastRec j _).z ∈ Bc
      rw [hlast]
      exact hV
  refine (measure_mono_ae hsub).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hterm : ∀ j : Fin (nMax S), (compLaw prior score N tf Kc)
      ((frestrictLe₂ (π := fun _ : ℕ => Rec S) (le_of_lt j.2)) ⁻¹' (firstOcc ρ j ∩ (C.state j) ⁻¹' Bc)) =
      (Measure.map (C.state j) ((finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S)
        (kap S prior score N tf Kc true) j).restrict (firstOcc ρ j))) Bc := by
    intro j
    have h1 := Measure.map_apply (μ := compLaw prior score N tf Kc)
      (measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) (le_of_lt j.2)) (hEm j)
    rw [← h1]
    unfold compLaw
    rw [finiteHistoryLaw_map_frestrictLe₂ (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true)
      (le_of_lt j.2)]
    rw [Measure.map_apply (C.measurable_state j) hBm, Measure.restrict_apply (C.measurable_state j hBm)]
    rw [Set.inter_comm]
  simp only [hterm]
  rw [← Finset.sum_range (fun j => (Measure.map (C.state j) ((finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S)
    (kap S prior score N tf Kc true) j).restrict (firstOcc ρ j))) Bc)]
  have := Measure.le_iff'.1 hrs Bc
  rw [Measure.coe_finsetSum, Finset.sum_apply] at this
  exact this

/-- The sum over the potential intervals of depth `i` of the failure probabilities under `q_s`
(`sum_failure_prob_le`, `virtual_failures`), evaluated on a coupling of the marginals `q_s`. -/
theorem sum_q_le (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) (hsmall : AuxDisplacementSmall S cv) {i : ℕ}
    (hi : i < (Gr S).fineDepth) :
    ∑ m ∈ range ((Gr S).rootCount * 2 ^ i),
        (Channel.outputLaw prior ((Gr S).start ⟨i, m⟩)).real
          {z | ¬ VirtualCerts S ((Gr S).mesh i) prior ((Gr S).start ⟨i, m⟩) z cv} ≤
      virtualFailureConst S cv * (1 + (Gr S).span) *
        (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i) := by
  let μ : Measure (ℝ → Pt S) := Measure.infinitePi (fun s : ℝ => Channel.outputLaw prior s)
  have hZm : ∀ p ∈ (Gr S).coarse, Measurable ((fun (s : ℝ) (ω : ℝ → Pt S) => ω s) ((Gr S).start p)) :=
    fun p _ => measurable_pi_apply _
  have hZ : ∀ p ∈ (Gr S).coarse, μ.map ((fun (s : ℝ) (ω : ℝ → Pt S) => ω s) ((Gr S).start p)) =
      Channel.outputLaw prior ((Gr S).start p) := fun p _ => Measure.infinitePi_map_eval _ _
  have h1 := virtual_failures (prior := prior) (Z := fun (s : ℝ) (ω : ℝ → Pt S) => ω s) hprior hdim hcv0 hcv1 hsmall μ
    hZm hZ hi
  rw [expected_failRV_eq S cv hZm hZ hi] at h1
  exact h1

/-- **`E 𝓕_h ≤ K_vf (1 + L_u)(d⋆ h + e^{-𝔏₁}/h)` for the executed virtual failures of the comparison process.** -/
theorem integral_failRV_le (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) (hsmall : AuxDisplacementSmall S cv) {i : ℕ}
    (hi : i < (Gr S).fineDepth) :
    ∫ x, (Gr S).failRV (vfRun prior N cv) i x ∂(compLaw prior score N tf Kc) ≤
      virtualFailureConst S cv * (1 + (Gr S).span) *
        (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i) := by
  refine le_trans ?_ (sum_q_le prior hprior hdim hcv0 hcv1 hsmall hi)
  have hfun : (Gr S).failRV (vfRun prior N cv) i = fun x : RecHist S (nMax S) =>
      ∑ m ∈ range ((Gr S).rootCount * 2 ^ i), if vfRun prior N cv x ⟨i, m⟩ then (1 : ℝ) else 0 := by
    funext x
    unfold V3Grid.failRV V3Grid.failCount
    rw [Finset.natCast_card_filter]
  have hind : ∀ m, (fun x : RecHist S (nMax S) => if vfRun prior N cv x ⟨i, m⟩ then (1 : ℝ) else 0) =
      Set.indicator {x | vfRun prior N cv x ⟨i, m⟩} (fun _ => (1 : ℝ)) := by
    intro m; funext x; simp [Set.indicator]
  rw [hfun, integral_finsetSum _ (fun m _ => ?_)]
  · refine Finset.sum_le_sum fun m hm => ?_
    rw [hind, integral_indicator_const _ (measurableSet_vfRun (prior := prior) (N := N) cv ⟨i, m⟩), smul_eq_mul, mul_one]
    have hp : (⟨i, m⟩ : Σ _ : ℕ, ℕ) ∈ (Gr S).coarse := (Gr S).mem_coarse.2 ⟨hi, mem_range.1 hm⟩
    exact ENNReal.toReal_mono (measure_ne_top _ _) (prob_vfRun_le prior score N tf Kc cv hp)
  · rw [hind]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_vfRun (prior := prior) (N := N) cv ⟨i, m⟩)

-- AUX2 END
end Aux2

/-- **`E(Q_good - W_0)² ≤ V_0 = d⋆ 𝔏₂^{C_V}`** under the comparison process (`prop:count`, second moment; the
hypotheses are those of `count_of_virtual_failures`). -/
theorem qgood_second_moment {εsc : ℝ} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    (hscore : Measurable (Function.uncurry score))
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv : cv ≤ S.X.κ / 32000) (hsmall : AuxDisplacementSmall S cv)
    (hexp : Real.exp (-1 * S.L1) ≤ S.hF ^ 2) :
    ∫⁻ x, ENNReal.ofReal ((qgood prior N cv x - (Gr S).W0 S.sched.common.localAllowance) ^ 2)
        ∂(compLaw prior score N tf Kc) ≤
      ENNReal.ofReal (S.data.dstar * S.L2 ^ V3GridCountSchedule.CV S.c (virtualFailureExponent S cv)) := by
  have hκ := S.X.κ_le
  have hcv1 : cv ≤ 1 / 32000 := by
    have : S.X.κ / 32000 ≤ 1 / 32000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith
    linarith
  have hCvf := virtualFailureConst_le_pow (S := S) hcv0
  have hmeas : ∀ p, MeasurableSet {x : RecHist S (nMax S) | vfRun prior N cv x p} :=
    measurableSet_vfRun (prior := prior) (N := N) cv
  have hint := V3GridCountSchedule.Qgood_second_moment S (compLaw prior score N tf Kc) (vfRun prior N cv) hmeas
    (virtualFailureExponent S cv) 1 hexp (by
      intro i hi
      refine (integral_failRV_le prior score N tf Kc hprior hdim hcv0 hcv1 hsmall hi).trans ?_
      have hG := (Gr S).mesh_pos i
      have hspan := (Gr S).span_pos
      have hdstar : 0 ≤ S.data.dstar := (zero_le_one).trans S.data.one_le_dstar
      have hnn : 0 ≤ (1 + (Gr S).span) *
          (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i) := by positivity
      calc virtualFailureConst S cv * (1 + (Gr S).span) *
            (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i)
          = virtualFailureConst S cv * ((1 + (Gr S).span) *
            (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i)) := by ring
        _ ≤ S.L2 ^ virtualFailureExponent S cv * ((1 + (Gr S).span) *
            (S.data.dstar * (Gr S).mesh i + Real.exp (-1 * S.L1) / (Gr S).mesh i)) :=
            mul_le_mul_of_nonneg_right hCvf hnn
        _ = _ := by ring)
  -- integrability of the bounded measurable integrand
  have hfm : Measurable (fun x : RecHist S (nMax S) =>
      (qgood prior N cv x - (Gr S).W0 S.sched.common.localAllowance) ^ 2) :=
    ((measurable_qgood prior N cv).sub_const _).pow_const 2
  have hA := S.sched.common.localAllowance_pos
  have hbd : ∀ x : RecHist S (nMax S),
      (qgood prior N cv x - (Gr S).W0 S.sched.common.localAllowance) ^ 2 ≤
        (2 * S.sched.common.localAllowance * ∑ i ∈ range (Gr S).fineDepth, (Gr S).span / (Gr S).mesh i) ^ 2 := by
    intro x
    have e := (Gr S).Qgood_sub_W0 (vfRun prior N cv) S.sched.common.localAllowance x
    have e2 : qgood prior N cv x - (Gr S).W0 S.sched.common.localAllowance =
        2 * S.sched.common.localAllowance * (Gr S).failTotalRV (vfRun prior N cv) x := e
    rw [e2, (Gr S).failTotalRV_eq]
    refine pow_le_pow_left₀ (by
      have := Finset.sum_nonneg fun i (_ : i ∈ range (Gr S).fineDepth) => (Gr S).failRV_nonneg (vfRun prior N cv) i x
      positivity) ?_ 2
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (Gr S).failRV_le (vfRun prior N cv) i x)
      (by positivity)
  have hi : Integrable (fun x : RecHist S (nMax S) =>
      (qgood prior N cv x - (Gr S).W0 S.sched.common.localAllowance) ^ 2) (compLaw prior score N tf Kc) :=
    Integrable.of_bound hfm.aestronglyMeasurable
      ((2 * S.sched.common.localAllowance * ∑ i ∈ range (Gr S).fineDepth, (Gr S).span / (Gr S).mesh i) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbd x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hint

end SqrtDiffusion.Algorithm.V3Sampler
