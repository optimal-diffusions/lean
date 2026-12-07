import SqrtDiffusion.Algorithm.V3SamplerDef
import SqrtDiffusion.Algorithm.V3SamplerChain
import SqrtDiffusion.Algorithm.V3SamplerItemLemmas
import SqrtDiffusion.Algorithm.V3SamplerRel

/-! # The comparison process is an adaptive exact-transition chain

`docs/implementation/V3-sampler.md`.  The readouts `Rec.time`, `Rec.len`, the corrector rounds (phases `2` and `3`) and the
exact transition family `tf` turn the comparison process `finiteHistoryLaw (mu0 S) (kap … true) n` into an
`AdaptiveChain` (`V3SamplerChainDef`), except for the termination field `final_time`, which is a hypothesis here and is
proved from the loop invariants in `V3SamplerMain`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData}

/-! ### Readouts -/

theorem Rec.time_phase1 (r : Rec S) (h : r.phase = 1) : r.time = Item.start S r.cur := by
  simp [Rec.time, h]

theorem Rec.time_phase2 (r : Rec S) (h : r.phase = 2) : r.time = Item.start S r.cur := by
  simp [Rec.time, h]

theorem Rec.time_phase3 (r : Rec S) (h : r.phase = 3) : r.time = Item.start S r.cur := by
  simp [Rec.time, h]

theorem Rec.time_phase4 (r : Rec S) (h : r.phase = 4) : r.time = (Gr S).uMax := by
  simp [Rec.time, h]

theorem measurable_time_rec : Measurable (fun r : Rec S => r.time) := by
  have : Measurable (fun p : ℕ × Item => if p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 then Item.start S p.2 else (Gr S).uMax) :=
    Measurable.of_discrete
  exact this.comp ((measurable_phase S).prodMk (measurable_cur S))

theorem measurable_len_rec : Measurable (fun r : Rec S => r.len) := by
  have : Measurable (fun p : ℕ × Item =>
      if p.1 = 2 then Item.stop S p.2 - Item.start S p.2
      else if p.1 = 3 then (Gr S).uMax - Item.start S p.2 else 0) := Measurable.of_discrete
  exact this.comp ((measurable_phase S).prodMk (measurable_cur S))

theorem Rec.time_ge (r : Rec S) : (Gr S).uMin ≤ r.time := by
  unfold Rec.time
  split_ifs
  · exact Item.uMin_le_start S _
  · exact (Gr S).uMin_lt_uMax.le

theorem Rec.time_le (r : Rec S) : r.time ≤ (Gr S).uMax := by
  unfold Rec.time
  split_ifs
  · exact Item.start_le_uMax S _
  · exact le_rfl

theorem Rec.len_nonneg (r : Rec S) : 0 ≤ r.len := by
  unfold Rec.len
  split_ifs with h2 h3
  · by_cases hv : Item.valid S r.cur
    · have := Item.start_lt_stop S hv
      linarith
    · simp [Item.start, Item.stop, hv]
  · have := Item.start_le_uMax S r.cur
    linarith
  · exact le_rfl

theorem Rec.len_phase2 (r : Rec S) (h : r.phase = 2) : r.len = Item.stop S r.cur - Item.start S r.cur := by
  simp [Rec.len, h]

theorem Rec.len_phase3 (r : Rec S) (h : r.phase = 3) : r.len = (Gr S).uMax - Item.start S r.cur := by
  simp [Rec.len, h]

theorem Rec.time_add_len_le (r : Rec S) (h : r.IsCorr) : r.time + r.len ≤ (Gr S).uMax := by
  rcases h with h | h
  · rw [Rec.time_phase2 r h, Rec.len_phase2 r h]
    have := Item.stop_le_uMax S r.cur
    linarith
  · rw [Rec.time_phase3 r h, Rec.len_phase3 r h]
    linarith

/-- The visited times take values in a countable set. -/
def timeSet (S : DirApproxSchedData) : Set ℝ := Set.range (fun c : Item => Item.start S c) ∪ {(Gr S).uMax}

theorem countable_timeSet : (timeSet S).Countable :=
  (Set.countable_range _).union (Set.countable_singleton _)

theorem Rec.time_mem (r : Rec S) : r.time ∈ timeSet S := by
  unfold Rec.time timeSet
  split_ifs
  · exact Or.inl ⟨r.cur, rfl⟩
  · exact Or.inr rfl

/-! ### The predictor and tests round does not move time or state -/

section Ready

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)

theorem readyG_time_z (r : Rec S) (hr : r.phase = 1) (sd : Seeds S) :
    (readyG S prior score N (readyKey S r) (r.z, sd)).time = r.time ∧
      (readyG S prior score N (readyKey S r) (r.z, sd)).z = r.z := by
  unfold readyG readyKey
  by_cases h1 : Item.valid S r.cur
  · by_cases h2 : OutOfBudget S N r.Q
    · simp [h1, h2, Rec.time, hr]
    · by_cases h3 : r.cur.1 = 1
      · simp [h1, h2, h3, Rec.time, hr]
      · have h0 : r.cur.1 = 0 := by
          rcases h1 with h | h
          · exact h.1
          · exact absurd h.1 h3
        by_cases h4 : accDec S score (Item.toCoarse r.cur) r.z sd = true
        · simp [h1, h2, h3, h4, Rec.time, hr]
        · by_cases h5 : Item.refinable S r.cur
          · simp [h1, h2, h3, h4, h5, Rec.time, hr, Item.start_left S h1 h0 h5]
          · simp [h1, h2, h3, h4, h5, Rec.time, hr]
  · simp [h1, Rec.time, hr, Item.start]

end Ready

/-! ### Corrector rounds -/

theorem corrRec_time (r : Rec S) (hr : r.phase = 2) (z' : Pt S) : (corrRec S r z').time = r.time + r.len := by
  rw [Rec.time_phase2 r hr, Rec.len_phase2 r hr]
  by_cases hv : Item.valid S r.cur
  · have hn := Item.start_next S hv
    rcases Item.valid_next S hv with hv' | hd
    · have e : corrRec S r z' = Rec.mk 1 (Item.next S r.cur) z' r.Q r.halt r.exc r.dflt r.sd := by
        unfold corrRec; rw [if_pos hv, if_pos hv']
      rw [e]
      simp only [Rec.time, Rec.mk, Rec.phase, Rec.cur]
      simp [hn]
    · have hu : Item.stop S r.cur = (Gr S).uMax := by rw [← hn, hd, Item.start_done]
      have e : corrRec S r z' = Rec.mk 4 Item.done z' r.Q r.halt r.exc r.dflt r.sd := by
        unfold corrRec; rw [if_pos hv, hd, if_neg (Item.not_valid_done S)]
      rw [e]
      simp [Rec.time, hu]
  · have e : corrRec S r z' = Rec.mk 4 Item.done z' r.Q r.halt r.exc r.dflt r.sd := by
      unfold corrRec; rw [if_neg hv, if_neg (Item.not_valid_done S)]
    rw [e]
    have h1 : Item.start S r.cur = (Gr S).uMax := by simp [Item.start, hv]
    have h2 : Item.stop S r.cur = (Gr S).uMax := by simp [Item.stop, hv]
    simp [Rec.time, h1, h2]

theorem haltComp_time (r : Rec S) (hr : r.phase = 3) (z' : Pt S) : (haltComp S r z').time = r.time + r.len := by
  rw [Rec.time_phase3 r hr, Rec.len_phase3 r hr]
  simp [haltComp, Rec.time]

/-! ### The chain -/

section Chain

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

theorem lastRec_append (i : ℕ) (y : RecHist S i) (x : Rec S) :
    lastRec (i + 1) (historyAppend (X := fun _ : ℕ => Rec S) i y x) = x :=
  historyAppend_last (X := fun _ : ℕ => Rec S) i y x

theorem kap_succ_apply (i : ℕ) (y : RecHist S (i + 1)) :
    kap S prior score N tf Kc true (i + 1) y = stepKernel S prior score N tf Kc true (lastRec (i + 1) y) := rfl

theorem kap_zero_apply (y : RecHist S 0) :
    kap S prior score N tf Kc true 0 y = (Channel.outputLaw prior (Gr S).uMin).map (initRec S) := by
  simp [kap, initKernel, Kernel.comap_apply]

/-- The corrector round of the comparison process: the new state is an exact transition. -/
theorem stepKernel_corr_apply (r : Rec S) (hr : r.phase = 2) :
    stepKernel S prior score N tf Kc true r = (Lcomp S prior tf r.cur r).map (corrRec S r) := by
  have : stepKernel S prior score N tf Kc true r = corrComp S prior tf r := by
    simp only [stepKernel, kernelOfCountable_apply, stepFam, hr]
    simp
  rw [this]
  unfold corrComp
  rw [kernelOfCountable_apply]
  exact drawThen_apply _ _ (measurable_corrRec S) r

theorem stepKernel_halt_apply (r : Rec S) (hr : r.phase = 3) :
    stepKernel S prior score N tf Kc true r = (LcompEnd S prior tf r.cur r).map (haltComp S r) := by
  have : stepKernel S prior score N tf Kc true r = haltCompK S prior tf r := by
    simp only [stepKernel, kernelOfCountable_apply, stepFam, hr]
    simp
  rw [this]
  unfold haltCompK
  rw [kernelOfCountable_apply]
  exact drawThen_apply _ _ (measurable_haltComp S) r

/-- The corrector set: phases `2` and `3` (not at round `0`). -/
def compCorr (i : ℕ) : Set (RecHist S i) := if i = 0 then ∅ else {y | (lastRec i y).IsCorr}

theorem measurableSet_compCorr (i : ℕ) : MeasurableSet (compCorr (S := S) i) := by
  unfold compCorr
  split_ifs
  · exact MeasurableSet.empty
  · have hp : Measurable (fun y : RecHist S i => (lastRec i y).phase) :=
      (measurable_phase S).comp (measurable_lastRec i)
    have : {y : RecHist S i | (lastRec i y).IsCorr} =
        (fun y => (lastRec i y).phase) ⁻¹' {2, 3} := by
      ext y; simp [Rec.IsCorr]
    rw [this]
    exact hp (Set.toFinite _).measurableSet

/-- Round `i ≥ 1` outside the corrector rounds: time and state are unchanged. -/
theorem idle_ae (i : ℕ) (y : RecHist S (i + 1)) (hy : y ∉ compCorr (i + 1)) :
    ∀ᵐ x ∂(kap S prior score N tf Kc true (i + 1) y),
      x.time = (lastRec (i + 1) y).time ∧ x.z = (lastRec (i + 1) y).z := by
  rw [kap_succ_apply]
  set r := lastRec (i + 1) y with hrdef
  have hnc : ¬ r.IsCorr := by
    simpa [compCorr] using hy
  filter_upwards [stepKernel_ae_StepRel prior score N tf Kc r] with x hx
  unfold StepRel at hx
  by_cases h1 : r.phase = 1
  · rw [if_pos h1] at hx
    rw [hx]
    exact readyG_time_z prior score N r h1 x.sd
  · rw [if_neg h1] at hx
    have h2 : r.phase ≠ 2 := fun h => hnc (Or.inl h)
    have h3 : r.phase ≠ 3 := fun h => hnc (Or.inr h)
    rw [if_neg h2, if_neg h3] at hx
    rw [hx]
    exact ⟨rfl, rfl⟩

theorem corr_time_ae (i : ℕ) (y : RecHist S (i + 1)) (hy : y ∈ compCorr (i + 1)) :
    ∀ᵐ x ∂(kap S prior score N tf Kc true (i + 1) y),
      x.time = (lastRec (i + 1) y).time + (lastRec (i + 1) y).len := by
  rw [kap_succ_apply]
  set r := lastRec (i + 1) y with hrdef
  have hc : r.IsCorr := by simpa [compCorr] using hy
  filter_upwards [stepKernel_ae_StepRel prior score N tf Kc r] with x hx
  unfold StepRel at hx
  rcases hc with h2 | h3
  · rw [if_neg (by omega), if_pos h2] at hx
    rw [hx]
    exact corrRec_time r h2 x.z
  · rw [if_neg (by omega), if_neg (by omega), if_pos h3] at hx
    rw [hx]
    exact haltComp_time r h3 x.z

theorem corr_law_eq (i : ℕ) (y : RecHist S (i + 1)) (hy : y ∈ compCorr (i + 1)) :
    (kap S prior score N tf Kc true (i + 1) y).map (fun x => x.z) =
      tf.Tr (lastRec (i + 1) y).time ((lastRec (i + 1) y).time + (lastRec (i + 1) y).len,
        (lastRec (i + 1) y).z) := by
  rw [kap_succ_apply]
  set r := lastRec (i + 1) y with hrdef
  have hc : r.IsCorr := by simpa [compCorr] using hy
  have hz : Measurable (fun x : Rec S => x.z) := measurable_recz S
  have hf2 : Measurable (corrRec S r) := (measurable_corrRec S).comp measurable_prodMk_left
  have hf3 : Measurable (haltComp S r) := (measurable_haltComp S).comp measurable_prodMk_left
  rcases hc with h2 | h3
  · rw [stepKernel_corr_apply prior score N tf Kc r h2, Measure.map_map hz hf2]
    have e : (fun x : Rec S => x.z) ∘ corrRec S r = id := funext (corrRec_z r)
    rw [e, Measure.map_id, Rec.time_phase2 r h2, Rec.len_phase2 r h2]
    simp [Lcomp, Kernel.comap_apply]
  · rw [stepKernel_halt_apply prior score N tf Kc r h3, Measure.map_map hz hf3]
    have e : (fun x : Rec S => x.z) ∘ haltComp S r = id := funext (haltComp_z r)
    rw [e, Measure.map_id, Rec.time_phase3 r h3, Rec.len_phase3 r h3]
    simp [LcompEnd, Kernel.comap_apply]

/-- The history law after the initialization. -/
theorem law_one : finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) 1 =
    ((Channel.outputLaw prior (Gr S).uMin).map (initRec S)).map
      (historyAppend (X := fun _ : ℕ => Rec S) 0 (fun _ => default)) := by
  rw [finiteHistoryLaw_succ_historyStep, finiteHistoryLaw_zero, mu0]
  rw [Measure.dirac_bind (Kernel.measurable _), historyStep_apply, kap_zero_apply]

theorem init_time_ae : ∀ᵐ y ∂(finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S)
    (kap S prior score N tf Kc true) 1), (lastRec 1 y).time = (Gr S).uMin := by
  rw [law_one prior score N tf Kc]
  have hm1 : Measurable (historyAppend (X := fun _ : ℕ => Rec S) 0 (fun _ => default)) :=
    measurable_historyAppend_left 0 _
  have hm2 : Measurable (fun y : RecHist S 1 => (lastRec 1 y).time) :=
    measurable_time_rec.comp (measurable_lastRec 1)
  rw [ae_map_iff hm1.aemeasurable (measurableSet_eq_fun hm2 measurable_const)]
  refine (ae_map_iff (measurable_initRec S).aemeasurable ?_).2 (ae_of_all _ fun z => ?_)
  · exact (measurableSet_eq_fun (hm2.comp hm1) measurable_const)
  · simp only [Function.comp, lastRec_append]
    simp [Rec.time, initRec]
    exact Item.start_init S

theorem init_law_eq : (finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S)
    (kap S prior score N tf Kc true) 1).map (fun y => (lastRec 1 y).z) = Channel.outputLaw prior (Gr S).uMin := by
  rw [law_one prior score N tf Kc]
  have hm1 : Measurable (historyAppend (X := fun _ : ℕ => Rec S) 0 (fun _ => default)) :=
    measurable_historyAppend_left 0 _
  have hz : Measurable (fun y : RecHist S 1 => (lastRec 1 y).z) :=
    (measurable_recz S).comp (measurable_lastRec 1)
  rw [Measure.map_map hz hm1, Measure.map_map (hz.comp hm1) (measurable_initRec S)]
  have : ((fun y : RecHist S 1 => (lastRec 1 y).z) ∘ (historyAppend (X := fun _ : ℕ => Rec S) 0 (fun _ => default)))
      ∘ initRec S = id := by
    funext z
    simp only [Function.comp, lastRec_append]
    rfl
  rw [this, Measure.map_id]

/-- **The comparison process is an adaptive exact-transition chain** (given its termination, `hfinal`). -/
def compChain (n : ℕ) (hfinal : ∀ᵐ y ∂(finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S)
    (kap S prior score N tf Kc true) n), (lastRec n y).time = (Gr S).uMax) :
    AdaptiveChain (X := fun _ : ℕ => Rec S) (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax n (mu0 S)
      (kap S prior score N tf Kc true) where
  tf := tf
  T := timeSet S
  countable_T := countable_timeSet
  time i y := (lastRec i y).time
  state i y := (lastRec i y).z
  Corr := compCorr
  len i y := (lastRec i y).len
  measurable_time i := measurable_time_rec.comp (measurable_lastRec i)
  measurable_state i := (measurable_recz S).comp (measurable_lastRec i)
  measurableSet_Corr := measurableSet_compCorr
  measurable_len i := measurable_len_rec.comp (measurable_lastRec i)
  time_mem i y _ := Rec.time_mem _
  time_ge i y _ := Rec.time_ge _
  time_le i y _ := Rec.time_le _
  len_nonneg i y := Rec.len_nonneg _
  corr_le i y hi hy := by
    have : (lastRec i y).IsCorr := by
      have h := hy; unfold compCorr at h
      rw [if_neg (by omega)] at h
      exact h
    exact Rec.time_add_len_le _ this
  Corr_zero y := by simp [compCorr]
  init_time := init_time_ae prior score N tf Kc
  init_law := init_law_eq prior score N tf Kc
  idle i y hi hy := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    filter_upwards [idle_ae prior score N tf Kc i' y hy] with x hx
    simpa only [lastRec_append] using hx
  corr_time i y hi hy := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    filter_upwards [corr_time_ae prior score N tf Kc i' y hy] with x hx
    simpa only [lastRec_append] using hx
  corr_law i y hi hy := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h := corr_law_eq prior score N tf Kc i' y hy
    simpa only [lastRec_append] using h
  final_time := hfinal

end Chain

end SqrtDiffusion.Algorithm.V3Sampler
