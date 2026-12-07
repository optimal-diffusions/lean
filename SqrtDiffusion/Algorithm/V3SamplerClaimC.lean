import SqrtDiffusion.Algorithm.V3SamplerRun
import SqrtDiffusion.Algorithm.V3ComparisonExceptions

/-! # Claim C for the concrete sampler: the first exception is rare

`docs/implementation/V3-sampler.md`; `top_down_proof.tex`, Section 6.1 (`cor:first-exception`).  The first exception of the
recorded history of the comparison process occurs at the execution of a potential interval whose starting point and fresh
seeds lie in the per-step exceptional set of the T5 layer; the restricted law of the starting states of each interval is
dominated by `q_s` (`AdaptiveChain.restricted_start`) and the seeds are fresh (the predictor round draws them from `seedLaw`).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData} (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]


section Aux

variable {prior score N}

/-- The first exception is created by the executed round: if the exception bit switches on, the round is the predictor
and tests round of a valid interval that passes the budget rule, and the interval's exceptional set contains the
starting state and the recorded seeds. -/
theorem stepRel_exc {a b : Rec S} (h : StepRel prior score N a b) (ha : a.exc = false) (hb : b.exc = true) :
    a.phase = 1 ∧ Item.valid S a.cur ∧ ¬ OutOfBudget S N a.Q ∧
      ((a.cur.1 = 1 ∧ a.z ∈ bndEx S prior score a.cur.2.1) ∨
        (a.cur.1 ≠ 1 ∧ (a.z, b.sd) ∈ coarseEx S prior score (Item.toCoarse a.cur))) := by
  rcases step_cases h with ⟨hp, hbr⟩ | ⟨hp, hbr⟩ | ⟨hp, hbr⟩ | ⟨hp, -, -, hbr⟩
  · refine ⟨hp, ?_⟩
    unfold readyG readyKey at hbr
    by_cases h1 : Item.valid S a.cur
    · by_cases h2 : OutOfBudget S N a.Q
      · exfalso
        simp only [h1, h2, not_true_eq_false, ite_true, ite_false] at hbr
        rw [hbr] at hb
        simp [Rec.exc, ha] at hb
      · refine ⟨h1, h2, ?_⟩
        by_cases h3 : a.cur.1 = 1
        · left
          refine ⟨h3, ?_⟩
          simp only [h1, h2, h3, not_true_eq_false, ite_false] at hbr
          rw [hbr] at hb
          simpa [Rec.mk, Rec.exc, ha] using hb
        · right
          refine ⟨h3, ?_⟩
          simp only [h1, h2, h3, not_true_eq_false, ite_false] at hbr
          by_cases h4 : accDec S score (Item.toCoarse a.cur) a.z b.sd = true
          · simp only [h4, ite_true] at hbr
            rw [hbr] at hb
            simpa [Rec.mk, Rec.exc, ha] using hb
          · by_cases h5 : Item.refinable S a.cur
            · simp only [h4, h5, ite_true] at hbr
              rw [hbr] at hb
              simpa [Rec.mk, Rec.exc, ha] using hb
            · simp only [h4, h5, ite_false] at hbr
              rw [hbr] at hb
              simpa [Rec.mk, Rec.exc, ha] using hb
    · exfalso
      simp only [h1, not_false_eq_true, ite_true] at hbr
      rw [hbr] at hb
      simp [Rec.exc, ha] at hb
  · exfalso
    rw [hbr, (corr_fields' a b.z).2.2] at hb
    rw [ha] at hb
    exact absurd hb (by simp)
  · exfalso
    rw [hbr, (halt_fields a b.z).2.2.2] at hb
    rw [ha] at hb
    exact absurd hb (by simp)
  · exfalso
    rw [hbr, ha] at hb
    exact absurd hb (by simp)

/-- The event `ρ^c_i` of the rounds that execute the interval `c`. -/
def rho (N : ℕ) (c : Item) (i : ℕ) : Set (RecHist S i) := {y | ReadyAt N c i y}

theorem rho_zero (N : ℕ) (c : Item) : rho (S := S) N c 0 = ∅ := by
  ext y
  simp [rho, ReadyAt]

theorem measurableSet_rho (N : ℕ) (c : Item) (i : ℕ) : MeasurableSet (rho (S := S) N c i) := by
  have hB : MeasurableSet {r : Rec S | r.phase = 1 ∧ r.cur = c ∧ ¬ OutOfBudget S N r.Q} := by
    have h1 : MeasurableSet {r : Rec S | r.phase = 1} := measurable_phase S (measurableSet_singleton 1)
    have h2 : MeasurableSet {r : Rec S | r.cur = c} := measurable_cur S (measurableSet_singleton c)
    have h3 : MeasurableSet {r : Rec S | ¬ OutOfBudget S N r.Q} :=
      (show Measurable (fun r : Rec S => r.Q) by fun_prop) (MeasurableSet.of_discrete (s := {q : ℕ | ¬ OutOfBudget S N q}))
    exact h1.inter (h2.inter h3)
  by_cases h : 1 ≤ i ∧ Item.valid S c
  · have : rho (S := S) N c i = lastRec i ⁻¹' {r : Rec S | r.phase = 1 ∧ r.cur = c ∧ ¬ OutOfBudget S N r.Q} := by
      ext y
      simp only [rho, ReadyAt, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨-, h1, h2, -, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h.1, h1, h2, h.2, h3⟩
    rw [this]
    exact measurable_lastRec i hB
  · have : rho (S := S) N c i = ∅ := by
      ext y
      simp only [rho, ReadyAt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, -, -, h2, -⟩
      exact h ⟨h1, h2⟩
    rw [this]
    exact MeasurableSet.empty

/-- The first exception is created by a single step of the chain (the exception bit is zero at the dummy coordinate). -/
theorem exc_first {n : ℕ} {x : RecHist S n} (hc : IsChain prior score N n (rr x)) (h0 : (rr x 0).exc = false)
    (hx : x ∈ ExcSet n) :
    ∃ j, 1 ≤ j ∧ j < n ∧ StepRel prior score N (rr x j) (rr x (j + 1)) ∧ (rr x j).exc = false ∧
      (rr x (j + 1)).exc = true := by
  obtain ⟨i, hi, hexc⟩ := hx
  have hP : ∃ m, m ≤ n ∧ (rr x m).exc = true := ⟨i, hi, by simpa [rr, hi] using hexc⟩
  have hm := Nat.find_spec hP
  have hmin := fun k (hk : k < Nat.find hP) => Nat.find_min hP hk
  set m := Nat.find hP with hmdef
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    rw [h0] at hm
    exact absurd hm.2 (by simp)
  have hm1 : m ≠ 1 := by
    intro h
    rw [h] at hm
    have := hc.init
    have e : (rr x 1).exc = false := by rw [this]; rfl
    rw [e] at hm
    exact absurd hm.2 (by simp)
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hjn : j < n := by have := hm.1; omega
  refine ⟨j, hj1, hjn, hc.step j hj1 hjn, ?_, by rw [← hj]; exact hm.2⟩
  have := hmin j (by omega)
  simpa [show j ≤ n from hjn.le] using this

/-- The first occurrence of the round of `c` at `i`, together with the event `E`. -/
def Aset (n : ℕ) (ρ : (i : ℕ) → Set (RecHist S i)) (E : ℕ → RecHist S n → Prop) (i : ℕ) : Set (RecHist S n) :=
  {x | ∃ h : i < n, frestrictLe₂ (π := fun _ : ℕ => Rec S) h.le x ∈ firstOcc ρ i ∧ E i x}

theorem readyAt_restrict {n k : ℕ} (hk : k ≤ n) (x : RecHist S n) (c : Item) :
    ReadyAt N c k (frestrictLe₂ (π := fun _ : ℕ => Rec S) hk x) ↔
      1 ≤ k ∧ (rr x k).phase = 1 ∧ (rr x k).cur = c ∧ Item.valid S c ∧ ¬ OutOfBudget S N (rr x k).Q := by
  simp only [ReadyAt, lastRec_restrict hk]

/-- An executed round is the first occurrence of its interval. -/
theorem firstOcc_of_exec {n : ℕ} {x : RecHist S n} (hc : IsChain prior score N n (rr x)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j < n) (hE : Exec (S := S) (N := N) (rr x) j) :
    frestrictLe₂ (π := fun _ : ℕ => Rec S) hjn.le x ∈ firstOcc (rho N (rr x j).cur) j := by
  refine ⟨?_, ?_⟩
  · exact (readyAt_restrict (N := N) hjn.le x _).2 ⟨hj1, hE.1, rfl, hE.2.1, hE.2.2⟩
  · rintro ⟨k, hk, hk1, hmem⟩
    have hkn : k ≤ n := by omega
    have hmem' : ReadyAt N (rr x j).cur k (frestrictLe₂ (π := fun _ : ℕ => Rec S) hkn x) := hmem
    obtain ⟨-, h1, h2, h3, h4⟩ := (readyAt_restrict (N := N) hkn x _).1 hmem'
    exact hc.exec_nodup hk1 hk hjn ⟨h1, by rw [h2]; exact h3, h4⟩ hE h2

theorem bnd_eq_of_valid {c : Item} (hc : Item.valid S c) (h1 : c.1 = 1) : c = Item.bnd c.2.1 := by
  rcases hc with ⟨h, _⟩ | ⟨_, _, h3⟩
  · omega
  · obtain ⟨a, b, d⟩ := c
    simp only at h1 h3
    subst h1 h3
    rfl

/-- **Containment**: the first exception happens at the first occurrence of an executed coarse or boundary interval, with
the corresponding exceptional event of the starting state and the seeds. -/
theorem exc_subset {n : ℕ} {x : RecHist S n} (hc : IsChain prior score N n (rr x)) (h0 : (rr x 0).exc = false)
    (hx : x ∈ ExcSet n) :
    (∃ p ∈ (Gr S).coarse, ∃ i ∈ range n, x ∈ Aset n (rho N (Item.coarse p))
        (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i) ∨
    (∃ b ∈ range (Gr S).boundaryCount, ∃ i ∈ range n, x ∈ Aset n (rho N (Item.bnd b))
        (fun i x => (rr x i).z ∈ bndEx S prior score b) i) := by
  obtain ⟨j, hj1, hjn, hstep, hxa, hxb⟩ := exc_first hc h0 hx
  obtain ⟨hph, hv, ho, hcase⟩ := stepRel_exc hstep hxa hxb
  have hE : Exec (S := S) (N := N) (rr x) j := ⟨hph, hv, ho⟩
  have hfo := firstOcc_of_exec hc hj1 hjn hE
  rcases hcase with ⟨h1, hz⟩ | ⟨h1, hz⟩
  · right
    have hb := bnd_eq_of_valid hv h1
    refine ⟨(rr x j).cur.2.1, Finset.mem_range.2 (Item.lt_boundaryCount_of_valid S hv h1), j,
      Finset.mem_range.2 hjn, hjn, ?_, hz⟩
    rw [← hb]
    exact hfo
  · left
    have h0' : (rr x j).cur.1 = 0 := by
      rcases Item.valid_cases S hv with h | h
      · exact h
      · exact absurd h h1
    have hcb := coarse_toCoarse h0'
    refine ⟨Item.toCoarse (rr x j).cur, Item.mem_coarse_of_valid S hv h0', j, Finset.mem_range.2 hjn, hjn, ?_, hz⟩
    rw [hcb]
    exact hfo

/-- **The first exception of the comparison process is the first source exception**: the first exceptional round is the first
occurrence of an executed coarse interval whose history lies in the actual source predictor exception `dirKLSourceException`
(replica tolerance `c_rep = KLSchedGuards.dirKLRepConst`, raw failures of the executed trace at the threshold `c_cov √a_h L_h`, cache included) or of a boundary
interval whose starting state lies in `bndEx` (cache error above `E_b`; see `mem_bndEx_iff_literal`).  The probability of this event
is bounded by `claimC_concrete`. -/
theorem exc_subset_literal {n : ℕ} {x : RecHist S n} (hc : IsChain prior score N n (rr x))
    (h0 : (rr x 0).exc = false) (hx : x ∈ ExcSet n) :
    (∃ p ∈ (Gr S).coarse, ∃ i ∈ range n, x ∈ Aset n (rho N (Item.coarse p))
        (fun i x => ((rr x i).z, seedAt S (rr x (i + 1)).sd p) ∈
          dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst) i) ∨
    (∃ b ∈ range (Gr S).boundaryCount, ∃ i ∈ range n, x ∈ Aset n (rho N (Item.bnd b))
        (fun i x => (rr x i).z ∈ bndEx S prior score b) i) :=
  exc_subset hc h0 hx

/-- The dummy coordinate of the history has no exception, almost surely. -/
theorem ae_exc_zero : ∀ᵐ x ∂(compLaw prior score N tf Kc), (rr x 0).exc = false := by
  have hn := Nat.zero_le (nMax S)
  have h := ae_of_ae_map (μ := compLaw prior score N tf Kc)
    (measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) hn).aemeasurable
    (p := fun y : RecHist S 0 => y = fun _ => default) (by
      unfold compLaw
      rw [finiteHistoryLaw_map_frestrictLe₂ _ _ hn, finiteHistoryLaw_zero]
      unfold mu0
      rw [ae_dirac_eq]
      rfl)
  filter_upwards [h] with x hx
  have : rr x 0 = default := by
    have h1 := congrFun hx ⟨0, mem_Iic.2 le_rfl⟩
    simpa [rr, frestrictLe₂] using h1
  rw [this]
  rfl

/-- The predictor and tests round: draw fresh seeds, then apply `readyG`. -/
theorem stepKernel_ready_apply (r : Rec S) (hr : r.phase = 1) :
    stepKernel S prior score N tf Kc true r =
      (seedLaw S).map (fun sd => readyG S prior score N (readyKey S r) (r.z, sd)) := by
  have hp := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  rw [stepKernel, kernelOfCountable_apply]
  simp only [stepFam, hr, readyKernel]
  rw [drawThen_apply _ _ (measurable_readyFun S prior hp score hs N), Kernel.const_apply]

/-- **One round**: the seeds recorded by the predictor and tests round at the starting state `z` are fresh, so the
exceptional event has probability `ν(ex_z)`. -/
theorem ready_prob {c : Item} (ex : Set (Pt S × Seeds S)) (hex : MeasurableSet ex) {i : ℕ} {y : RecHist S i}
    (hy : y ∈ rho N c i) :
    kap S prior score N tf Kc true i y {x : Rec S | ((lastRec i y).z, x.sd) ∈ ex} =
      seedLaw S {sd | ((lastRec i y).z, sd) ∈ ex} := by
  have hp := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  obtain ⟨h1, hph, -⟩ := hy
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [kap_succ_apply, stepKernel_ready_apply tf Kc _ hph]
  have hmeas : Measurable (fun sd : Seeds S => readyG S prior score N (readyKey S (lastRec (i' + 1) y)) ((lastRec (i' + 1) y).z, sd)) :=
    (measurable_readyFun S prior hp score hs N).comp measurable_prodMk_left
  have hm : MeasurableSet {x : Rec S | ((lastRec (i' + 1) y).z, x.sd) ∈ ex} :=
    ((measurable_const (a := (lastRec (i' + 1) y).z)).prodMk (measurable_recsd S)) hex
  rw [Measure.map_apply hmeas hm]
  congr 1
  ext sd
  simp [readyG_sd]

/-- The law of the recorded history through round `i`. -/
abbrev histLaw (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
    (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score] (i : ℕ) :
    Measure (RecHist S i) :=
  finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) i

/-- **The probability of a first-occurrence exception, as an integral over the starting states**. -/
theorem measure_Aset_ready (c : Item) (ex : Set (Pt S × Seeds S)) (hex : MeasurableSet ex) {i : ℕ}
    (hi : i < nMax S) :
    compLaw prior score N tf Kc (Aset (nMax S) (rho N c)
      (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ ex) i) =
    ∫⁻ y in firstOcc (rho N c) i, seedLaw S {sd | ((lastRec i y).z, sd) ∈ ex}
      ∂(histLaw prior score N tf Kc i) := by
  set B : Set (RecHist S (i + 1)) :=
    {y | frestrictLe₂ (π := fun _ : ℕ => Rec S) i.le_succ y ∈ firstOcc (rho N c) i ∧
      ((lastRec i (frestrictLe₂ (π := fun _ : ℕ => Rec S) i.le_succ y)).z, (lastRec (i + 1) y).sd) ∈ ex} with hB
  have hρ := measurableSet_rho (S := S) N c
  have hBm : MeasurableSet B := by
    refine ((measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) i.le_succ) (measurableSet_firstOcc _ hρ i)).inter ?_
    have : Measurable (fun y : RecHist S (i + 1) =>
        ((lastRec i (frestrictLe₂ (π := fun _ : ℕ => Rec S) i.le_succ y)).z, (lastRec (i + 1) y).sd)) :=
      (((measurable_recz S).comp ((measurable_lastRec i).comp
        (measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) i.le_succ))).prodMk
        ((measurable_recsd S).comp (measurable_lastRec (i + 1))))
    exact this hex
  have hset : Aset (nMax S) (rho N c) (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ ex) i =
      (frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.succ_le_of_lt hi)) ⁻¹' B := by
    ext x
    simp only [Aset, hB, Set.mem_ofPred_eq, Set.mem_preimage]
    have hc2 : frestrictLe₂ (π := fun _ : ℕ => Rec S) i.le_succ
        (frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.succ_le_of_lt hi) x) =
        frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x := rfl
    rw [hc2, lastRec_restrict hi.le, lastRec_restrict (Nat.succ_le_of_lt hi)]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hi, h1, h2⟩
  rw [hset, compLaw, ← Measure.map_apply (measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) (Nat.succ_le_of_lt hi)) hBm,
    finiteHistoryLaw_map_frestrictLe₂ _ _ (Nat.succ_le_of_lt hi), ← lintegral_indicator_one hBm,
    lintegral_law_succ i _ (measurable_one.indicator hBm), ← lintegral_indicator (measurableSet_firstOcc _ hρ i)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ firstOcc (rho N c) i
  · rw [Set.indicator_of_mem hy]
    have e : ∀ x : Rec S, B.indicator (1 : RecHist S (i + 1) → ℝ≥0∞) (historyAppend (X := fun _ : ℕ => Rec S) i y x) =
        {x : Rec S | ((lastRec i y).z, x.sd) ∈ ex}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      simp only [Set.indicator, hB, Set.mem_ofPred_eq, historyAppend_prefix, lastRec_append, hy, true_and, Pi.one_apply]
    simp only [e]
    have hm : MeasurableSet {x : Rec S | ((lastRec i y).z, x.sd) ∈ ex} :=
      ((measurable_const (a := (lastRec i y).z)).prodMk (measurable_recsd S)) hex
    rw [lintegral_indicator_const hm, one_mul]
    exact ready_prob tf Kc ex hex hy.1
  · rw [Set.indicator_of_notMem hy]
    have e : ∀ x : Rec S, B.indicator (1 : RecHist S (i + 1) → ℝ≥0∞) (historyAppend (X := fun _ : ℕ => Rec S) i y x) = 0 := by
      intro x
      simp only [Set.indicator, hB, Set.mem_ofPred_eq, historyAppend_prefix, hy, false_and, ite_false]
    simp [e]

/-- The unnormalized law of the starting states of the first occurrences, at round `i`, of the executions of `c`. -/
def startLaw (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
    (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]
    (c : Item) (i : ℕ) : Measure (Pt S) :=
  ((histLaw prior score N tf Kc i).restrict (firstOcc (rho N c) i)).map (fun y => (lastRec i y).z)

/-- **`eq:restricted-start`**: the sum over the rounds of the restricted laws of the starting states of `c` is dominated
by `q_s`, `s = start c`. -/
theorem startLaw_sum_le (c : Item) :
    ∑ i ∈ range (nMax S), startLaw prior score N tf Kc c i ≤ Channel.outputLaw prior (Item.start S c) := by
  have hn : 1 ≤ nMax S := by unfold nMax; omega
  exact (compChainN prior score N tf Kc).restricted_start hn (Item.uMin_le_start S c) (Item.start_le_uMax S c)
    (rho N c) (measurableSet_rho N c) (rho_zero N c) (fun i y hy => by
      obtain ⟨-, hph, hcur, -⟩ := hy
      show (lastRec i y).time = _
      rw [Rec.time_phase1 _ hph, hcur])

/-- The probability of a first-occurrence exception of a boundary interval. -/
theorem measure_Aset_bnd (c : Item) (ex : Set (Pt S)) (hex : MeasurableSet ex) {i : ℕ} (hi : i < nMax S) :
    compLaw prior score N tf Kc (Aset (nMax S) (rho N c) (fun i x => (rr x i).z ∈ ex) i) =
      startLaw prior score N tf Kc c i ex := by
  have hρ := measurableSet_rho (S := S) N c
  have hB : MeasurableSet (firstOcc (rho N c) i ∩ (fun y : RecHist S i => (lastRec i y).z) ⁻¹' ex) :=
    (measurableSet_firstOcc _ hρ i).inter (((measurable_recz S).comp (measurable_lastRec i)) hex)
  have hset : Aset (nMax S) (rho N c) (fun i x => (rr x i).z ∈ ex) i =
      (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le) ⁻¹'
        (firstOcc (rho N c) i ∩ (fun y : RecHist S i => (lastRec i y).z) ⁻¹' ex) := by
    ext x
    simp only [Aset, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, lastRec_restrict hi.le]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hi, h1, h2⟩
  rw [hset, compLaw, ← Measure.map_apply (measurable_frestrictLe₂ (X := fun _ : ℕ => Rec S) hi.le) hB,
    finiteHistoryLaw_map_frestrictLe₂ _ _ hi.le]
  unfold startLaw
  have hz : Measurable (fun y : RecHist S i => (lastRec i y).z) := (measurable_recz S).comp (measurable_lastRec i)
  rw [Measure.map_apply hz hex, Measure.restrict_apply (hz hex), Set.inter_comm]

/-- The seeds of the coarse step at depth `p.1` are distributed as `dirApproxV3KLSeedLaw` (the marginal of the product). -/
theorem seedLaw_map_seedAt (p : Σ _ : ℕ, ℕ) (hp : p.1 < (Gr S).fineDepth) :
    (seedLaw S).map (fun sd => seedAt S sd p) =
      dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d) := by
  have h := (measurePreserving_eval (fun i : Fin (Gr S).fineDepth =>
    dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh i)) (Fin S.data.d)) (⟨p.1, hp⟩ : Fin (Gr S).fineDepth)).map_eq
  have e : (fun sd : Seeds S => seedAt S sd p) = Function.eval (⟨p.1, hp⟩ : Fin (Gr S).fineDepth) := by
    funext sd
    simp [seedAt, hp]
  rw [e]
  exact h

/-- **The coarse intervals**: the probability of the first-occurrence exceptions of the executions of the coarse interval
`p` is at most any `StepBound` of its per-step exception. -/
theorem measure_coarse_le (p : Σ _ : ℕ, ℕ) (hp : p ∈ (Gr S).coarse) {b : ℝ≥0∞}
    (hb : StepBound (Channel.outputLaw prior) ((Gr S).start p)
      (dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d))
      (dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst) b) :
    compLaw prior score N tf Kc (⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.coarse p))
      (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i) ≤ b := by
  have hprior := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hscore := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have hv : Item.valid S (Item.coarse p) := (Item.valid_coarse_iff S (c := Item.coarse p) rfl).2 hp
  have hfd : p.1 < (Gr S).fineDepth := Item.depth_lt_fineDepth S hv rfl
  have hex := measurableSet_coarseEx S prior hprior score hscore p
  have hX := dirKLSourceException_measurable S ((Gr S).mesh p.1) prior score hscore ((Gr S).start p) hprior
    ((Gr S).mesh_pos p.1).le KLSchedGuards.dirKLRepConst
  set μ : Measure (Pt S) := ∑ i ∈ range (nMax S), startLaw prior score N tf Kc (Item.coarse p) i with hμ
  have hμq : μ ≤ Channel.outputLaw prior ((Gr S).start p) := by
    have := startLaw_sum_le (prior := prior) (score := score) (N := N) tf Kc (Item.coarse p)
    rwa [Item.start_coarse S hv rfl] at this
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμq
  have hμ1 : μ Set.univ ≤ 1 := (Measure.le_iff'.1 hμq Set.univ).trans prob_le_one
  have hφ : ∀ z : Pt S, seedLaw S {sd | (z, sd) ∈ coarseEx S prior score p} =
      (dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d))
        ((Prod.mk z) ⁻¹' dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst) := by
    intro z
    rw [← seedLaw_map_seedAt p hfd, Measure.map_apply (measurable_seedAt p) (measurable_prodMk_left hX)]
    rfl
  have hφm : Measurable (fun z : Pt S => seedLaw S {sd | (z, sd) ∈ coarseEx S prior score p}) :=
    measurable_measure_prodMk_left hex
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ i ∈ range (nMax S), compLaw prior score N tf Kc (Aset (nMax S) (rho N (Item.coarse p))
        (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i)
      = ∑ i ∈ range (nMax S), ∫⁻ z, seedLaw S {sd | (z, sd) ∈ coarseEx S prior score p}
          ∂(startLaw prior score N tf Kc (Item.coarse p) i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [measure_Aset_ready tf Kc (Item.coarse p) _ hex (Finset.mem_range.1 hi), startLaw,
          lintegral_map hφm (show Measurable (fun y : RecHist S i => (lastRec i y).z) from
          (measurable_recz S).comp (measurable_lastRec i))]
    _ = ∫⁻ z, seedLaw S {sd | (z, sd) ∈ coarseEx S prior score p} ∂μ := by
        rw [hμ, lintegral_finsetSum_measure]
    _ = (μ.prod (dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d)))
          (dirKLSourceException S ((Gr S).mesh p.1) prior score ((Gr S).start p) KLSchedGuards.dirKLRepConst) := by
        rw [Measure.prod_apply hX]
        simp only [hφ]
    _ ≤ b := hb μ hfin hμq hμ1

/-- **The boundary intervals**: the probability of the first-occurrence exceptions of the executions of the boundary
interval `b` is at most the bound `β` on the per-step exception against every finite measure dominated by `q_s`. -/
theorem measure_bnd_le (b : ℕ) (hb : b < (Gr S).boundaryCount) {β : ℝ≥0∞}
    (hβ : ∀ μ : Measure (Pt S), IsFiniteMeasure μ → μ ≤ Channel.outputLaw prior ((Gr S).boundaryPiece b).left →
      μ Set.univ ≤ 1 → μ (bndEx S prior score b) ≤ β) :
    compLaw prior score N tf Kc (⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.bnd b))
      (fun i x => (rr x i).z ∈ bndEx S prior score b) i) ≤ β := by
  have hscore := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have hv : Item.valid S (Item.bnd b) := Or.inr ⟨rfl, hb, rfl⟩
  have hex := measurableSet_bndEx S prior score hscore b
  set μ : Measure (Pt S) := ∑ i ∈ range (nMax S), startLaw prior score N tf Kc (Item.bnd b) i with hμ
  have hμq : μ ≤ Channel.outputLaw prior ((Gr S).boundaryPiece b).left := by
    have := startLaw_sum_le (prior := prior) (score := score) (N := N) tf Kc (Item.bnd b)
    rwa [Item.start_bnd S hv rfl] at this
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμq
  have hμ1 : μ Set.univ ≤ 1 := (Measure.le_iff'.1 hμq Set.univ).trans prob_le_one
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ i ∈ range (nMax S), compLaw prior score N tf Kc (Aset (nMax S) (rho N (Item.bnd b))
        (fun i x => (rr x i).z ∈ bndEx S prior score b) i)
      = ∑ i ∈ range (nMax S), startLaw prior score N tf Kc (Item.bnd b) i (bndEx S prior score b) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact measure_Aset_bnd tf Kc (Item.bnd b) _ hex (Finset.mem_range.1 hi)
    _ = μ (bndEx S prior score b) := by
        rw [hμ, Measure.coe_finsetSum, Finset.sum_apply]
    _ ≤ β := hβ μ hfin hμq hμ1

end Aux

/-- **Claim C** (`claim:exceptions`) for the concrete comparison process: the first exception has probability at most
`LC ε_sc²/η + τ` with `LC = ((2 C_{𝔏₂}+5) C_u K + 10 + 2 C_u) 𝔏₂¹¹`, `L_u ≤ C_u 𝔏₁`, and `τ` any bound on the tail
`exceptionTail` (`V3ComparisonExceptions`). -/
theorem claimC_concrete {εsc : ℝ} (L : ApproxLayer S prior score (Gr S).uMax εsc) (Cu : ℝ) (hCu : 0 ≤ Cu)
    (hspan : (Gr S).span ≤ Cu * S.L1) (τ : ℝ) (htail : exceptionTail S (Gr S) ≤ τ) :
    (compLaw prior score N tf Kc).real (ExcSet (nMax S)) ≤
      ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 * εsc ^ 2 / S.eta + τ := by
  have hGc : (Gr S).hC = S.hC := rfl
  have hGf : (Gr S).hF = S.hF := rfl
  have hGu : (Gr S).uMax = -Real.log S.data.delta / 2 := SqrtDiffusion.Complexity.V3Count.uMax_eq S
  have hq : ∀ u, Channel.outputLaw prior u Set.univ ≤ 1 := fun u => prob_le_one
  -- the per-step bounds
  have hCoarse : ∀ p ∈ (Gr S).coarse,
      compLaw prior score N tf Kc (⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.coarse p))
        (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i) ≤
      ENNReal.ofReal (coarseSlope S εsc * (Gr S).mesh p.1 + coarseTail S) := by
    intro p hp
    refine measure_coarse_le tf Kc p hp ?_
    have hF : S.hF < (Gr S).mesh p.1 := hGf ▸ (Gr S).hF_lt_mesh hp
    have hhi : (Gr S).mesh p.1 ≤ S.hC := hGc ▸ (Gr S).mesh_le_hC p.1
    have h4 := (Gr S).start_add_four_le hp
    have hu := SqrtDiffusion.Algorithm.DirectApprox.KLParamTable.hu_of_four S hF.le (umax := (Gr S).uMax) h4
    have hs : (Gr S).start p ≤ -Real.log S.data.delta / 2 := hGu ▸ ((Gr S).start_lt_uMax hp).le
    exact stepBound_coarse_source L.cal L.hκ L.hκmix hF hhi prior L.hprior score L.hscore
      ((Gr S).start p) (Gr S).uMax εsc L.hass hu hs L.hd
  have hBnd : ∀ j ∈ range (Gr S).boundaryCount,
      compLaw prior score N tf Kc (⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.bnd j))
        (fun i x => (rr x i).z ∈ bndEx S prior score j) i) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1)) := by
    intro j hj
    have hjb := Finset.mem_range.1 hj
    refine measure_bnd_le tf Kc j hjb ?_
    intro μ hf hμ hμ1
    have hlt := boundaryPiece_left_lt (Gr S) hjb
    have h : (μ.prod (Measure.dirac PUnit.unit.{1})) (bndEx S prior score j ×ˢ Set.univ) ≤
        ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1)) :=
      stepBound_boundary S prior score L.hscore ((Gr S).boundaryPiece j).length L.hass hlt.le L.hcm L.hCm
        (hGu ▸ hlt.le) L.hd μ hf hμ hμ1
    rw [Measure.prod_prod, measure_univ, mul_one] at h
    exact h
  -- the union bound
  have hae : ExcSet (nMax S) ≤ᵐ[compLaw prior score N tf Kc]
      ((⋃ p ∈ (Gr S).coarse, ⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.coarse p))
          (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i) ∪
        (⋃ j ∈ range (Gr S).boundaryCount, ⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.bnd j))
          (fun i x => (rr x i).z ∈ bndEx S prior score j) i)) := by
    filter_upwards [ae_isChain prior score N tf Kc, ae_exc_zero tf Kc] with x hc h0 hx
    rcases exc_subset hc h0 hx with ⟨p, hp, i, hi, hxA⟩ | ⟨b, hb, i, hi, hxA⟩
    · left
      simp only [Set.mem_iUnion]
      exact ⟨p, hp, i, hi, hxA⟩
    · right
      simp only [Set.mem_iUnion]
      exact ⟨b, hb, i, hi, hxA⟩
  have hPC : compLaw prior score N tf Kc (ExcSet (nMax S)) ≤
      ENNReal.ofReal ((Gr S).fineDepth * ((Gr S).span * coarseSlope S εsc) +
        (Gr S).fineDepth * ((Gr S).span / (Gr S).hF * coarseTail S) +
        (Gr S).boundaryCount * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1))) := by
    have hd2 := S.d2_pos
    have hL2 := S.L2_pos
    calc compLaw prior score N tf Kc (ExcSet (nMax S))
        ≤ compLaw prior score N tf Kc ((⋃ p ∈ (Gr S).coarse, ⋃ i ∈ range (nMax S), Aset (nMax S)
            (rho N (Item.coarse p)) (fun i x => ((rr x i).z, (rr x (i + 1)).sd) ∈ coarseEx S prior score p) i) ∪
          (⋃ j ∈ range (Gr S).boundaryCount, ⋃ i ∈ range (nMax S), Aset (nMax S) (rho N (Item.bnd j))
            (fun i x => (rr x i).z ∈ bndEx S prior score j) i)) := measure_mono_ae hae
      _ ≤ _ := measure_union_le _ _
      _ ≤ (∑ p ∈ (Gr S).coarse, ENNReal.ofReal (coarseSlope S εsc * (Gr S).mesh p.1 + coarseTail S)) +
          ∑ j ∈ range (Gr S).boundaryCount,
            (ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1))) := by
        refine add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hCoarse))
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hBnd))
      _ ≤ _ := by
        refine (add_le_add (coarse_ofReal_sum_le (Gr S) (coarseSlope_nonneg S εsc) (coarseTail_nonneg S))
          le_rfl).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity)
          (Real.exp_pos _).le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by
            have := coarseSlope_nonneg S εsc
            have := coarseTail_nonneg S
            have := (Gr S).span_pos
            have := (Gr S).hF_pos
            positivity) (by positivity)]
  -- the arithmetic of `firstException_prob_le'` and `firstException_claimC`
  have hη := S.sched.eta_pos
  have hη1 : S.eta ≤ 1 := (SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary.eta_le_half S).trans (by norm_num)
  have hd := S.d2_pos
  have hL2 := S.L2_pos
  have hε : 0 ≤ εsc ^ 2 := sq_nonneg εsc
  have hK := dirKLPredScoreConst_nonneg S
  have hNb : 0 ≤ ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) := by positivity
  have hA0 : 0 ≤ (Gr S).fineDepth * ((Gr S).span * coarseSlope S εsc) +
        (Gr S).fineDepth * ((Gr S).span / (Gr S).hF * coarseTail S) +
        (Gr S).boundaryCount * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1)) := by
    have := coarseSlope_nonneg S εsc
    have := coarseTail_nonneg S
    have := (Gr S).span_pos
    have := (Gr S).hF_pos
    positivity
  have hAle : (Gr S).fineDepth * ((Gr S).span * coarseSlope S εsc) +
        (Gr S).fineDepth * ((Gr S).span / (Gr S).hF * coarseTail S) +
        (Gr S).boundaryCount * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1)) ≤
      ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 * εsc ^ 2 / S.eta + τ := by
    have h1 : ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) ≤
        ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 / S.eta := by
      have e : ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) =
          ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 := by ring
      rw [e, le_div_iff₀ hη]
      have : 0 ≤ ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 := by positivity
      nlinarith
    have e2 : ((Gr S).fineDepth : ℝ) * ((Gr S).span * coarseSlope S εsc) =
        (((Gr S).fineDepth : ℝ) * (Gr S).span * (dirKLPredScoreConst S * S.L2 ^ 9)) * εsc ^ 2 / S.eta := by
      unfold coarseSlope
      ring
    have e3 : ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1)) =
        ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + (Gr S).boundaryCount * Real.exp (-S.L1) := by
      ring
    have hcoef := exceptionCoef_le S (Gr S) hGc hGf Cu hCu hspan
    have hcoef' : exceptionCoef S (Gr S) * εsc ^ 2 / S.eta ≤
        ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 * εsc ^ 2 / S.eta :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hε) hη.le
    have e4 : exceptionCoef S (Gr S) * εsc ^ 2 / S.eta =
        (((Gr S).fineDepth : ℝ) * (Gr S).span * (dirKLPredScoreConst S * S.L2 ^ 9)) * εsc ^ 2 / S.eta +
        ((Gr S).boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 / S.eta := by
      unfold exceptionCoef
      ring
    have htl : exceptionTail S (Gr S) = ((Gr S).fineDepth : ℝ) * ((Gr S).span / (Gr S).hF * coarseTail S) +
        (Gr S).boundaryCount * Real.exp (-S.L1) := rfl
    rw [e3, e2]
    linarith
  have hPle := hPC.trans (ENNReal.ofReal_le_ofReal hAle)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hPle).trans_eq (ENNReal.toReal_ofReal (hA0.trans hAle))

end SqrtDiffusion.Algorithm.V3Sampler
