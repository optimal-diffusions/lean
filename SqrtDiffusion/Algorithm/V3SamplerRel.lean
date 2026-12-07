import SqrtDiffusion.Algorithm.V3SamplerDef
import SqrtDiffusion.Algorithm.V3SamplerChain

/-! # The support relation of the comparison process

`docs/implementation/V3-sampler.md`.  `StepRel r r'` says that `r'` is a possible successor of the record `r` in the comparison
process: the deterministic content of the round kernels (the predictor and tests round is `readyG` applied to the fresh seeds that
`r'` records; the corrector round is `corrRec` with the new state `r'.z`; the halting round is `haltComp`; other phases are idle).
`RelP` adds the initialization at round `0`.  The comparison process satisfies `RelP` at every round, almost surely.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData} (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)

/-- `r'` is a possible successor of `r` in the comparison process. -/
def StepRel (r r' : Rec S) : Prop :=
  if r.phase = 1 then r' = readyG S prior score N (readyKey S r) (r.z, r'.sd)
  else if r.phase = 2 then r' = corrRec S r r'.z
  else if r.phase = 3 then r' = haltComp S r r'.z
  else r' = r

/-- The relation of round `i`: the initialization at `i = 0`, `StepRel` at the last record afterwards. -/
def RelP (i : ℕ) (y : RecHist S i) (x : Rec S) : Prop :=
  if i = 0 then x = initRec S x.z else StepRel prior score N (lastRec i y) x

variable (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

theorem measurableSet_StepRel :
    MeasurableSet {p : Rec S × Rec S | StepRel prior score N p.1 p.2} := by
  have hp := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have h1 : Measurable (fun p : Rec S × Rec S => p.1.phase) := (measurable_phase S).comp measurable_fst
  have e1 : Measurable (fun p : Rec S × Rec S =>
      readyG S prior score N (readyKey S p.1) (p.1.z, p.2.sd)) :=
    (measurable_readyFun S prior hp score hs N).comp (measurable_fst.prodMk ((measurable_recsd S).comp measurable_snd))
  have e2 : Measurable (fun p : Rec S × Rec S => corrRec S p.1 p.2.z) :=
    (measurable_corrRec S).comp (measurable_fst.prodMk ((measurable_recz S).comp measurable_snd))
  have e3 : Measurable (fun p : Rec S × Rec S => haltComp S p.1 p.2.z) :=
    (measurable_haltComp S).comp (measurable_fst.prodMk ((measurable_recz S).comp measurable_snd))
  have m1 := measurableSet_eq_fun (measurable_snd (α := Rec S) (β := Rec S)) e1
  have m2 := measurableSet_eq_fun (measurable_snd (α := Rec S) (β := Rec S)) e2
  have m3 := measurableSet_eq_fun (measurable_snd (α := Rec S) (β := Rec S)) e3
  have m4 := measurableSet_eq_fun (measurable_snd (α := Rec S) (β := Rec S)) (measurable_fst (α := Rec S) (β := Rec S))
  have ph : ∀ k : ℕ, MeasurableSet {p : Rec S × Rec S | p.1.phase = k} := fun k => h1 (measurableSet_singleton k)
  have : {p : Rec S × Rec S | StepRel prior score N p.1 p.2} =
      ({p | p.1.phase = 1} ∩ {p | p.2 = readyG S prior score N (readyKey S p.1) (p.1.z, p.2.sd)}) ∪
      (({p | p.1.phase = 2} ∩ {p | p.2 = corrRec S p.1 p.2.z}) ∪
      (({p | p.1.phase = 3} ∩ {p | p.2 = haltComp S p.1 p.2.z}) ∪
      (({p | p.1.phase ≠ 1 ∧ p.1.phase ≠ 2 ∧ p.1.phase ≠ 3}) ∩ {p | p.2 = p.1}))) := by
    ext p
    simp only [StepRel, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    by_cases a : p.1.phase = 1
    · simp [a]
    · by_cases b : p.1.phase = 2
      · simp [b]
      · by_cases c : p.1.phase = 3
        · simp [c]
        · simp [a, b, c]
  rw [this]
  refine (( ph 1).inter m1).union (((ph 2).inter m2).union (((ph 3).inter m3).union ?_))
  refine MeasurableSet.inter ?_ m4
  have : {p : Rec S × Rec S | p.1.phase ≠ 1 ∧ p.1.phase ≠ 2 ∧ p.1.phase ≠ 3} =
      ({p | p.1.phase = 1} ∪ {p | p.1.phase = 2} ∪ {p | p.1.phase = 3})ᶜ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]; omega
  rw [this]
  exact (((ph 1).union (ph 2)).union (ph 3)).compl

theorem measurableSet_RelP (i : ℕ) :
    MeasurableSet {p : RecHist S i × Rec S | RelP prior score N i p.1 p.2} := by
  by_cases hi : i = 0
  · have : {p : RecHist S i × Rec S | RelP prior score N i p.1 p.2} = {p | p.2 = initRec S p.2.z} := by
      ext p; simp [RelP, hi]
    rw [this]
    exact measurableSet_eq_fun measurable_snd ((measurable_initRec S).comp ((measurable_recz S).comp measurable_snd))
  · have : {p : RecHist S i × Rec S | RelP prior score N i p.1 p.2} =
        (fun p : RecHist S i × Rec S => (lastRec i p.1, p.2)) ⁻¹' {p : Rec S × Rec S | StepRel prior score N p.1 p.2} := by
      ext p; simp [RelP, hi]
    rw [this]
    exact ((measurable_lastRec i).comp measurable_fst |>.prodMk measurable_snd) (measurableSet_StepRel prior score N)

omit [SamplerHyp S prior score] in
theorem readyG_sd (k : ReadyKey) (x : Pt S × Seeds S) : (readyG S prior score N k x).sd = x.2 := by
  unfold readyG
  split_ifs <;> rfl

theorem corrRec_z (r : Rec S) (z' : Pt S) : (corrRec S r z').z = z' := rfl

theorem haltComp_z (r : Rec S) (z' : Pt S) : (haltComp S r z').z = z' := rfl

theorem initRec_z (z : Pt S) : (initRec S z).z = z := rfl

theorem measurableSet_StepRel_section (r : Rec S) :
    MeasurableSet {x : Rec S | StepRel prior score N r x} :=
  measurable_prodMk_left (measurableSet_StepRel prior score N)

omit [∀ c, IsMarkovKernel (Kc c)] in
theorem stepKernel_ae_StepRel (r : Rec S) :
    ∀ᵐ x ∂(stepKernel S prior score N tf Kc true r), StepRel prior score N r x := by
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have hp := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hm := measurableSet_StepRel_section prior score N r
  rw [stepKernel, kernelOfCountable_apply]
  rcases hph : r.phase with _ | _ | _ | _ | k
  · simp only [stepFam, Kernel.id_apply]
    rw [ae_dirac_iff hm]
    simp [StepRel, hph]
  · have hmeas : Measurable (fun sd : Seeds S => readyG S prior score N (readyKey S r) (r.z, sd)) :=
      (measurable_readyFun S prior hp score hs N).comp measurable_prodMk_left
    simp only [stepFam, readyKernel]
    rw [drawThen_apply _ _ (measurable_readyFun S prior hp score hs N), Kernel.const_apply]
    refine (ae_map_iff hmeas.aemeasurable hm).2 (ae_of_all _ fun sd => ?_)
    simp [StepRel, hph, readyG_sd]
  · simp only [stepFam, ite_true, corrComp]
    rw [kernelOfCountable_apply, drawThen_apply _ _ (measurable_corrRec S)]
    refine (ae_map_iff ((measurable_corrRec S).comp measurable_prodMk_left).aemeasurable hm).2 (ae_of_all _ fun z => ?_)
    simp [StepRel, hph, corrRec_z]
  · simp only [stepFam, ite_true, haltCompK]
    rw [kernelOfCountable_apply, drawThen_apply _ _ (measurable_haltComp S)]
    refine (ae_map_iff ((measurable_haltComp S).comp measurable_prodMk_left).aemeasurable hm).2 (ae_of_all _ fun z => ?_)
    simp [StepRel, hph, haltComp_z]
  · simp only [stepFam, Kernel.id_apply]
    rw [ae_dirac_iff hm]
    have h1 : r.phase ≠ 1 := by omega
    have h2 : r.phase ≠ 2 := by omega
    have h3 : r.phase ≠ 3 := by omega
    simp [StepRel, h1, h2, h3]

set_option linter.unusedSectionVars false in
theorem kap_ae_RelP (i : ℕ) (y : RecHist S i) :
    ∀ᵐ x ∂(kap S prior score N tf Kc true i y), RelP prior score N i y x := by
  cases i with
  | zero =>
    have hm : MeasurableSet {x : Rec S | RelP prior score N 0 y x} := by
      have : {x : Rec S | RelP prior score N 0 y x} = {x | x = initRec S x.z} := by
        ext x; simp [RelP]
      rw [this]
      exact measurableSet_eq_fun measurable_id ((measurable_initRec S).comp (measurable_recz S))
    simp only [kap, Kernel.comap_apply, initKernel, Kernel.const_apply, ite_true]
    refine (ae_map_iff (measurable_initRec S).aemeasurable hm).2 (ae_of_all _ fun z => ?_)
    simp [RelP, initRec_z]
  | succ i =>
    simp only [kap, Kernel.comap_apply]
    filter_upwards [stepKernel_ae_StepRel prior score N tf Kc (lastRec (i + 1) y)] with x hx
    simpa [RelP] using hx

/-- **The comparison process follows `RelP` at every round, almost surely.** -/
theorem ae_chain_RelP (n : ℕ) :
    ∀ᵐ x : RecHist S n ∂(finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) n),
      ∀ (i : ℕ) (hi : i < n),
      RelP prior score N i (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x) (x ⟨i + 1, mem_Iic.2 hi⟩) := by
  exact ae_step_chain (X := fun _ : ℕ => Rec S) (μ := mu0 S) (κ := kap S prior score N tf Kc true)
    (fun i y x => RelP prior score N i y x) (fun i y => kap_ae_RelP prior score N tf Kc i y)
    (fun i => measurableSet_RelP prior score N i) n

end SqrtDiffusion.Algorithm.V3Sampler
