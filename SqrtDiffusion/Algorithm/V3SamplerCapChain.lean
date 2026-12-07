import SqrtDiffusion.Algorithm.V3SamplerRun

/-! # Termination and the budget rule for the implementation process

`docs/implementation/V3-cap.md`; `top_down_proof.tex`, Theorem `thm:main` ("terminates on every execution after at most `N`
score evaluations"), paragraph *Termination and the cap* and the budget rule of Section 3.1.

The chain invariants of `V3SamplerInv` are proved for sequences of records related by `StepRel`, the support relation of the
*comparison process*.  The implementation process `kap … false` differs from it only in the corrector round (kernel `Kc` instead of
an exact transition: same deterministic content `corrRec`) and in the halting round (`haltImpl`, the default output, instead of
`haltComp`).  Both differ from the comparison records only in the default-output bit `dflt`, which no invariant reads.  We erase
that bit (`Rec.erase`) and show:

* `ae_isChain_impl`: almost surely, the erased recorded history of the implementation (with an arbitrary corrector kernel family)
  is an `IsChain`, so every invariant of `V3SamplerInv` (termination `phase_end`, the reservation count `Q_eq`, each potential
  interval executed at most once, the dyadic rule, the number of corrector rounds) applies to the implementation, and holds on
  *every* sequence of records satisfying `IsChain` (not only almost surely);
* `IsChain.budget`: the budget rule `A_loc · Q ≤ N` is an invariant (a reservation is only made when `A_loc (Q + 1) ≤ N`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData}

/-- Forget the default-output bit of a record (the implementation sets it only in the halting round). -/
def Rec.erase (r : Rec S) : Rec S := Rec.mk r.phase r.cur r.z r.Q r.halt r.exc false r.sd

@[simp] theorem erase_phase (r : Rec S) : r.erase.phase = r.phase := rfl
@[simp] theorem erase_cur (r : Rec S) : r.erase.cur = r.cur := rfl
@[simp] theorem erase_z (r : Rec S) : r.erase.z = r.z := rfl
@[simp] theorem erase_Q (r : Rec S) : r.erase.Q = r.Q := rfl
@[simp] theorem erase_halt (r : Rec S) : r.erase.halt = r.halt := rfl
@[simp] theorem erase_exc (r : Rec S) : r.erase.exc = r.exc := rfl
@[simp] theorem erase_sd (r : Rec S) : r.erase.sd = r.sd := rfl

theorem measurable_erase : Measurable (Rec.erase (S := S)) :=
  measurable_mkRec S (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    measurable_const (by fun_prop)

theorem erase_initRec (z : Pt S) : (initRec S z).erase = initRec S z := rfl

theorem erase_readyG (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
    (k : ReadyKey) (x : Pt S × Seeds S) :
    (readyG S prior score N k x).erase =
      readyG S prior score N (k.1, k.2.1, k.2.2.1, k.2.2.2.1, false) x := by
  unfold readyG
  split_ifs <;> rfl

theorem erase_corrRec (r : Rec S) (z' : Pt S) : (corrRec S r z').erase = corrRec S r.erase z' := rfl

theorem erase_haltImpl (r : Rec S) : (haltImpl S r).erase = haltComp S r.erase r.z := rfl

variable {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {score : ℝ → Pt S → Pt S} {N : ℕ}

/-! ### The implementation follows the support relation of the comparison process, up to the default-output bit -/

section Impl

variable (prior score N)
variable (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

theorem measurableSet_StepRel_erase_section (r : Rec S) :
    MeasurableSet {x : Rec S | StepRel prior score N r.erase x.erase} :=
  (measurableSet_StepRel_section prior score N r.erase).preimage measurable_erase

theorem stepKernel_false_ae_StepRel (r : Rec S) :
    ∀ᵐ x ∂(stepKernel S prior score N tf Kc false r), StepRel prior score N r.erase x.erase := by
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have hp := SamplerHyp.hprior (S := S) (prior := prior) (score := score)
  have hm := measurableSet_StepRel_erase_section prior score N r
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
    have e := erase_readyG prior score N (readyKey S r) (r.z, sd)
    simp only [StepRel, erase_phase, hph, ↓reduceIte, erase_z, erase_sd]
    rw [e, readyG_sd]
    rfl
  · simp only [stepFam, Bool.false_eq_true, ite_false, corrImpl]
    rw [kernelOfCountable_apply, drawThen_apply _ _ (measurable_corrRec S)]
    refine (ae_map_iff ((measurable_corrRec S).comp measurable_prodMk_left).aemeasurable hm).2
      (ae_of_all _ fun z => ?_)
    simp [StepRel, hph, erase_corrRec]
    rfl
  · simp only [stepFam, Bool.false_eq_true, ite_false, haltImplK, Kernel.deterministic_apply]
    rw [ae_dirac_iff hm]
    simp [StepRel, hph]
    rfl
  · simp only [stepFam, Kernel.id_apply]
    rw [ae_dirac_iff hm]
    have h1 : r.phase ≠ 1 := by omega
    have h2 : r.phase ≠ 2 := by omega
    have h3 : r.phase ≠ 3 := by omega
    simp [StepRel, h1, h2, h3]

/-- The relation of round `i` of the implementation: the initialization at `i = 0`, `StepRel` of the erased records afterwards. -/
def RelPE (i : ℕ) (y : RecHist S i) (x : Rec S) : Prop :=
  if i = 0 then x = initRec S x.z else StepRel prior score N (lastRec i y).erase x.erase

variable {prior score N}

theorem measurableSet_RelPE (i : ℕ) :
    MeasurableSet {p : RecHist S i × Rec S | RelPE prior score N i p.1 p.2} := by
  by_cases hi : i = 0
  · have : {p : RecHist S i × Rec S | RelPE prior score N i p.1 p.2} = {p | p.2 = initRec S p.2.z} := by
      ext p; simp [RelPE, hi]
    rw [this]
    exact measurableSet_eq_fun measurable_snd ((measurable_initRec S).comp ((measurable_recz S).comp measurable_snd))
  · have : {p : RecHist S i × Rec S | RelPE prior score N i p.1 p.2} =
        (fun p : RecHist S i × Rec S => ((lastRec i p.1).erase, p.2.erase)) ⁻¹'
          {p : Rec S × Rec S | StepRel prior score N p.1 p.2} := by
      ext p; simp [RelPE, hi]
    rw [this]
    exact (((measurable_erase.comp (measurable_lastRec i)).comp measurable_fst).prodMk
      (measurable_erase.comp measurable_snd)) (measurableSet_StepRel prior score N)

variable (prior score N)

set_option linter.unusedSectionVars false in
theorem kap_false_ae_RelPE (i : ℕ) (y : RecHist S i) :
    ∀ᵐ x ∂(kap S prior score N tf Kc false i y), RelPE prior score N i y x := by
  cases i with
  | zero =>
    have hm : MeasurableSet {x : Rec S | RelPE prior score N 0 y x} := by
      have : {x : Rec S | RelPE prior score N 0 y x} = {x | x = initRec S x.z} := by
        ext x; simp [RelPE]
      rw [this]
      exact measurableSet_eq_fun measurable_id ((measurable_initRec S).comp (measurable_recz S))
    simp only [kap, Kernel.comap_apply, initKernel, Kernel.const_apply, Bool.false_eq_true, ite_false]
    refine (ae_map_iff (measurable_initRec S).aemeasurable hm).2 (ae_of_all _ fun z => ?_)
    simp [RelPE, initRec_z]
  | succ i =>
    simp only [kap, Kernel.comap_apply]
    filter_upwards [stepKernel_false_ae_StepRel prior score N tf Kc (lastRec (i + 1) y)] with x hx
    simpa [RelPE] using hx

/-- **The implementation follows `RelPE` at every round, almost surely.** -/
theorem ae_chain_RelPE (n : ℕ) :
    ∀ᵐ x : RecHist S n ∂(finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc false) n),
      ∀ (i : ℕ) (hi : i < n),
      RelPE prior score N i (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x) (x ⟨i + 1, mem_Iic.2 hi⟩) :=
  ae_step_chain (X := fun _ : ℕ => Rec S) (μ := mu0 S) (κ := kap S prior score N tf Kc false)
    (fun i y x => RelPE prior score N i y x) (fun i y => kap_false_ae_RelPE prior score N tf Kc i y)
    (fun i => measurableSet_RelPE i) n

/-- **The law of the recorded history of the implementation** (corrector kernel family `Kc`, default output after halting). -/
def implLaw : Measure (RecHist S (nMax S)) :=
  finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc false) (nMax S)

variable {prior score N}

/-- **The erased recorded history of the implementation is a chain, almost surely.**  Hence every invariant of
`V3SamplerInv` holds along the recorded history of the implementation. -/
theorem ae_isChain_impl :
    ∀ᵐ x ∂(implLaw prior score N tf Kc), IsChain prior score N (nMax S) (fun i => (rr x i).erase) := by
  filter_upwards [ae_chain_RelPE prior score N tf Kc (nMax S)] with x hx
  have hn : 1 < nMax S := by unfold nMax; omega
  refine ⟨?_, ?_⟩
  · have h0 := hx 0 (by omega)
    simp only [RelPE, ite_true] at h0
    rw [rr_succ (x := x) (by omega : 0 < nMax S)] at h0
    exact congrArg Rec.erase h0
  · intro i h1 hi
    have h0 := hx i hi
    have hi0 : i ≠ 0 := by omega
    simp only [RelPE, hi0, ite_false] at h0
    rw [lastRec_restrict hi.le, rr_succ (x := x) hi] at h0
    exact h0

end Impl

/-! ### Invariants of every chain -/

namespace IsChain

variable {n : ℕ} {r : ℕ → Rec S}

/-- **The budget rule is an invariant**: the reserved allowance `A_loc · Q` never exceeds the cap `N`. -/
theorem budget (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    S.sched.common.localAllowance * ((r i).Q : ℝ) ≤ N := by
  revert hi
  induction i, h1 using Nat.le_induction with
  | base =>
    intro _
    have : (r 1).Q = 0 := by rw [h.init]; rfl
    simp [this]
  | succ k hk ih =>
    intro hk1
    have ih := ih (by omega)
    rw [step_Q (h.step k hk (by omega))]
    by_cases hc : (r k).phase = 1 ∧ Item.valid S (r k).cur ∧ ¬ OutOfBudget S N (r k).Q
    · rw [ite01_pos _ hc]
      have := hc.2.2
      unfold OutOfBudget at this
      push_cast
      linarith [not_lt.1 this]
    · rw [ite01_neg _ hc]
      simpa using ih

end IsChain

end SqrtDiffusion.Algorithm.V3Sampler
