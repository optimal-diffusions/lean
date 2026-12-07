import SqrtDiffusion.Simulation.FiniteAttempts
import SqrtDiffusion.Probability.TotalVariation

/-!
# Exact laws of finite capped rejection

The acceptance event and proposal are evaluated on the same seed. A fresh
independent seed is used only after a rejection. Accepted mass is retained as
a submeasure; exhaustion returns the specified fallback and is never dropped.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace SqrtDiffusion.Simulation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def acceptanceEvent (accept : Ω → Bool) : Set Ω := {ω | accept ω = true}

def rejectionEvent (accept : Ω → Bool) : Set Ω := {ω | accept ω = false}

theorem measurableSet_acceptanceEvent (accept : Ω → Bool) (haccept : Measurable accept) :
    MeasurableSet (acceptanceEvent accept) := haccept (measurableSet_singleton true)

theorem measurableSet_rejectionEvent (accept : Ω → Bool) (haccept : Measurable accept) :
    MeasurableSet (rejectionEvent accept) := haccept (measurableSet_singleton false)

omit [MeasurableSpace Ω] in
theorem rejectionEvent_eq_compl (accept : Ω → Bool) :
    rejectionEvent accept = (acceptanceEvent accept)ᶜ := by
  ext ω
  cases accept ω <;> simp [rejectionEvent, acceptanceEvent]

/-- The single-attempt accepted proposal submeasure, with its original mass. -/
noncomputable def singleAccepted (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E) :
    Measure E := (μ.restrict (acceptanceEvent accept)).map proposal

/-- Actual output law of the finite loop, including its fallback branch. -/
noncomputable def outputLaw (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) (R : ℕ) : Measure E :=
  (attemptArrayLaw μ R).map (runOutput accept proposal fallback R)

/-- The original probability mass of successful executions, pushed to their output. -/
noncomputable def acceptedSubmeasure (μ : Measure Ω) (accept : Ω → Bool)
    (proposal : Ω → E) (fallback : E) (R : ℕ) : Measure E :=
  ((attemptArrayLaw μ R).restrict {a | runAccepted accept R a = true}).map
    (runOutput accept proposal fallback R)

instance isProbabilityMeasure_outputLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (accept : Ω → Bool)
    (proposal : Ω → E) (fallback : E) (R : ℕ) :
    IsProbabilityMeasure (outputLaw μ accept proposal fallback R) := by
  unfold outputLaw
  infer_instance

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem attemptOutput_preimage (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) (R : ℕ) (s : Set E) :
    runOutput accept proposal fallback (R + 1) ⁻¹' s =
      (acceptanceEvent accept ∩ proposal ⁻¹' s) ×ˢ Set.univ ∪
        rejectionEvent accept ×ˢ (runOutput accept proposal fallback R ⁻¹' s) := by
  ext a
  cases h : accept a.1 <;>
    simp [runOutput, acceptanceEvent, rejectionEvent, h]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem attemptOutput_disjoint (accept : Ω → Bool) (proposal : Ω → E)
    (s : Set E) (t : Set (AttemptArray Ω R)) :
    Disjoint ((acceptanceEvent accept ∩ proposal ⁻¹' s) ×ˢ (Set.univ : Set (AttemptArray Ω R)))
      (rejectionEvent accept ×ˢ t) := by
  apply Set.disjoint_left.mpr
  rintro a ha hb
  have htrue := ha.1.1
  have hfalse := hb.1
  change accept a.1 = true at htrue
  change accept a.1 = false at hfalse
  rw [htrue] at hfalse
  contradiction

theorem outputLaw_zero (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) : outputLaw μ accept proposal fallback 0 = Measure.dirac fallback := by
  simp only [outputLaw, attemptArrayLaw, runOutput, Measure.map_const]
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _), one_smul]

theorem outputLaw_succ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    outputLaw μ accept proposal fallback (R + 1) = singleAccepted μ accept proposal +
      μ (rejectionEvent accept) • outputLaw μ accept proposal fallback R := by
  ext s hs
  rw [outputLaw, Measure.map_apply
    (measurable_runOutput accept proposal fallback haccept hproposal _) hs,
    attemptOutput_preimage]
  change (μ.prod (attemptArrayLaw μ R)) _ = _
  rw [measure_union (attemptOutput_disjoint accept proposal s _)
    ((measurableSet_rejectionEvent accept haccept).prod
      (measurable_runOutput accept proposal fallback haccept hproposal R hs)),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    Measure.add_apply, Measure.smul_apply]
  simp only [singleAccepted, outputLaw, Measure.map_apply hproposal hs,
    Measure.restrict_apply (hproposal hs),
    Measure.map_apply (measurable_runOutput accept proposal fallback haccept hproposal R) hs,
    smul_eq_mul]
  rw [Set.inter_comm]

theorem exhaustion_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (R : ℕ) :
    attemptArrayLaw μ R {a | runAccepted accept R a = false} =
      μ (rejectionEvent accept) ^ R := by
  induction R with
  | zero =>
    simp only [runAccepted, Set.ofPred_true, attemptArrayLaw, pow_zero]
    exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  | succ R ih =>
    have heq : {a : AttemptArray Ω (R + 1) | runAccepted accept (R + 1) a = false} =
        rejectionEvent accept ×ˢ {a | runAccepted accept R a = false} := by
      ext a
      cases h : accept a.1 <;> simp [runAccepted, rejectionEvent, h]
    rw [heq]
    change (μ.prod (attemptArrayLaw μ R)) _ = _
    rw [Measure.prod_prod, ih, pow_succ, mul_comm]

theorem acceptedSubmeasure_zero (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) : acceptedSubmeasure μ accept proposal fallback 0 = 0 := by
  simp [acceptedSubmeasure, runAccepted]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem acceptedOutput_event (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) (R : ℕ) (s : Set E) :
    runOutput accept proposal fallback (R + 1) ⁻¹' s ∩
        {a | runAccepted accept (R + 1) a = true} =
      (acceptanceEvent accept ∩ proposal ⁻¹' s) ×ˢ Set.univ ∪
        rejectionEvent accept ×ˢ
          (runOutput accept proposal fallback R ⁻¹' s ∩ {a | runAccepted accept R a = true}) := by
  ext a
  cases h : accept a.1 <;>
    simp [runOutput, runAccepted, acceptanceEvent, rejectionEvent, h]

theorem acceptedSubmeasure_succ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    acceptedSubmeasure μ accept proposal fallback (R + 1) = singleAccepted μ accept proposal +
      μ (rejectionEvent accept) • acceptedSubmeasure μ accept proposal fallback R := by
  ext s hs
  rw [acceptedSubmeasure, Measure.map_apply
    (measurable_runOutput accept proposal fallback haccept hproposal _) hs,
    Measure.restrict_apply (measurable_runOutput accept proposal fallback haccept hproposal _ hs),
    acceptedOutput_event]
  change (μ.prod (attemptArrayLaw μ R)) _ = _
  have hflag : MeasurableSet {a | runAccepted accept R a = true} := by
    convert measurable_runAccepted accept haccept R (measurableSet_singleton true) using 1
    ext a
    simp
  rw [measure_union (attemptOutput_disjoint accept proposal s _)
    ((measurableSet_rejectionEvent accept haccept).prod
      ((measurable_runOutput accept proposal fallback haccept hproposal R hs).inter
        hflag)),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    Measure.add_apply, Measure.smul_apply]
  simp only [singleAccepted, acceptedSubmeasure, Measure.map_apply hproposal hs,
    Measure.restrict_apply (hproposal hs),
    Measure.map_apply (measurable_runOutput accept proposal fallback haccept hproposal R) hs,
    Measure.restrict_apply (measurable_runOutput accept proposal fallback haccept hproposal R hs),
    smul_eq_mul]
  rw [Set.inter_comm]

/-- The finite geometric multiplier preserves the successful submeasure's mass. -/
noncomputable def rejectionSum (q : ℝ≥0∞) (R : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range R, q ^ i

theorem rejectionSum_zero (q : ℝ≥0∞) : rejectionSum q 0 = 0 := by
  simp [rejectionSum]

theorem rejectionSum_succ (q : ℝ≥0∞) (R : ℕ) :
    rejectionSum q (R + 1) = 1 + q * rejectionSum q R := by
  simp only [rejectionSum, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum]
  rw [add_comm]

theorem acceptedSubmeasure_eq_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    acceptedSubmeasure μ accept proposal fallback R =
      rejectionSum (μ (rejectionEvent accept)) R • singleAccepted μ accept proposal := by
  induction R with
  | zero => simp [acceptedSubmeasure_zero, rejectionSum_zero]
  | succ R ih =>
    rw [acceptedSubmeasure_succ μ accept proposal fallback haccept hproposal R, ih,
      rejectionSum_succ]
    simp [add_smul, mul_smul]

theorem outputLaw_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    outputLaw μ accept proposal fallback R =
      rejectionSum (μ (rejectionEvent accept)) R • singleAccepted μ accept proposal +
        μ (rejectionEvent accept) ^ R • Measure.dirac fallback := by
  induction R with
  | zero => simp [outputLaw_zero, rejectionSum_zero]
  | succ R ih =>
    rw [outputLaw_succ μ accept proposal fallback haccept hproposal R, ih,
      rejectionSum_succ, pow_succ']
    simp [add_smul, mul_smul, smul_add, add_assoc]

theorem singleAccepted_univ (μ : Measure Ω) (accept : Ω → Bool) (proposal : Ω → E)
    (hproposal : Measurable proposal) :
    singleAccepted μ accept proposal Set.univ = μ (acceptanceEvent accept) := by
  simp [singleAccepted, Measure.map_apply hproposal MeasurableSet.univ]

theorem acceptance_add_rejection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (haccept : Measurable accept) :
    μ (acceptanceEvent accept) + μ (rejectionEvent accept) = 1 := by
  rw [rejectionEvent_eq_compl]
  exact prob_add_prob_compl (measurableSet_acceptanceEvent accept haccept)

theorem rejection_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (haccept : Measurable accept) :
    μ (rejectionEvent accept) = 1 - μ (acceptanceEvent accept) := by
  rw [rejectionEvent_eq_compl, prob_compl_eq_one_sub
    (measurableSet_acceptanceEvent accept haccept)]

theorem exhaustion_le_two_thirds_pow (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (haccept : Measurable accept)
    (hmass : (1 / 3 : ℝ≥0∞) ≤ μ (acceptanceEvent accept)) (R : ℕ) :
    attemptArrayLaw μ R {a | runAccepted accept R a = false} ≤ (2 / 3 : ℝ≥0∞) ^ R := by
  rw [exhaustion_probability]
  apply pow_le_pow_left'
  rw [rejection_eq_one_sub μ accept haccept]
  calc
    1 - μ (acceptanceEvent accept) ≤ 1 - (1 / 3 : ℝ≥0∞) := tsub_le_tsub_left hmass 1
    _ = 2 / 3 := by
      apply (ENNReal.eq_sub_of_add_eq (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ∞) ?_).symm
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_add]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

end SqrtDiffusion.Simulation
