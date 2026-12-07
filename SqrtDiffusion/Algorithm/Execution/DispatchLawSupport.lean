import SqrtDiffusion.Algorithm.Execution.DispatchInitializationEntropy

/-! # Calibrated physical-cap and actual prepared-handoff support of the full law -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram

local instance sigmaDiscrete {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)] : DiscreteMeasurableSpace (Σ i, X i) where
  forall_measurableSet s := by
    change @MeasurableSet _ (⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance) s
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' s)
    exact MeasurableSet.of_discrete

local instance sumDiscrete {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] : DiscreteMeasurableSpace (X ⊕ Y) where
  forall_measurableSet _s := measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
local notation "E" => ExactControllerValue data
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "B" => DispatchBoundary schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "g" => exactGrid schedule shift hx0 hx1

/-- Observable tags are computed from the full boundary, without discarding its data. -/
def dispatchBoundaryPreparedFlag : B → Bool
  | .coarse _ _ _ out => out.2.2.1
  | _ => true

def dispatchBoundaryHandoffFlag : B → Bool
  | .fine .. | .coarse .. => true
  | _ => false

def dispatchBoundaryInitialFlag : B → Bool := by
  classical
  exact fun b => match b with
  | .fine a _ _ _ => decide (((g).intervalView a.val).left = schedule.common.uMin)
  | .coarse a _ _ _ => decide (((g).intervalView ((g).coarseInclusion a)).left = schedule.common.uMin)
  | _ => true

theorem measurable_dispatchBoundaryPreparedFlag :
    Measurable (dispatchBoundaryPreparedFlag schedule shift hx0 hx1) := by
  let f : DispatchBoundaryData schedule shift hx0 hx1 → Bool :=
    Sum.elim (fun _ => true) (Sum.elim (fun _ => true)
      (Sum.elim (fun _ => true) (fun q => q.2.2.2.2.2.1)))
  have hf : Measurable f := measurable_const.sumElim
    (measurable_const.sumElim (measurable_const.sumElim measurable_snd.snd.snd.snd.snd.fst))
  convert hf.comp (dispatchBoundaryMeasurableEquiv schedule shift hx0 hx1).measurable using 1
  funext b
  cases b <;> rfl

theorem measurable_dispatchBoundaryHandoffFlag :
    Measurable (dispatchBoundaryHandoffFlag schedule shift hx0 hx1) := by
  let f : DispatchBoundaryData schedule shift hx0 hx1 → Bool :=
    Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
      (Sum.elim (fun _ => true) (fun _ => true)))
  have hf : Measurable f := measurable_const.sumElim
    (measurable_const.sumElim (measurable_const.sumElim measurable_const))
  convert hf.comp (dispatchBoundaryMeasurableEquiv schedule shift hx0 hx1).measurable using 1
  funext b
  cases b <;> rfl

theorem measurable_dispatchBoundaryInitialFlag :
    Measurable (dispatchBoundaryInitialFlag schedule shift hx0 hx1) := by
  classical
  let f : F → Bool := fun a => decide (((g).intervalView a.val).left = schedule.common.uMin)
  let k : C → Bool := fun a => decide (((g).intervalView ((g).coarseInclusion a)).left = schedule.common.uMin)
  have hf : Measurable f := measurable_of_countable _
  have hk : Measurable k := measurable_of_countable _
  let h : DispatchBoundaryData schedule shift hx0 hx1 → Bool :=
    Sum.elim (fun _ => true) (Sum.elim (fun _ => true)
      (Sum.elim (fun q => f q.1) (fun q => k q.1)))
  have hh : Measurable h := measurable_const.sumElim
    (measurable_const.sumElim ((hf.comp measurable_fst).sumElim (hk.comp measurable_fst)))
  convert hh.comp (dispatchBoundaryMeasurableEquiv schedule shift hx0 hx1).measurable using 1
  funext b
  cases b <;> rfl

theorem dispatchBoundaryPreparedFlag_iff (b : B) :
    dispatchBoundaryPreparedFlag schedule shift hx0 hx1 b = true ↔ b.prepared := by
  cases b <;> simp [dispatchBoundaryPreparedFlag, DispatchBoundary.prepared]

theorem dispatchBoundaryHandoffFlag_iff (b : B) :
    dispatchBoundaryHandoffFlag schedule shift hx0 hx1 b = true ↔ b.isHandoff := by
  cases b <;> simp [dispatchBoundaryHandoffFlag, DispatchBoundary.isHandoff]

theorem dispatchBoundaryInitialFlag_iff (b : B) :
    dispatchBoundaryInitialFlag schedule shift hx0 hx1 b = true ↔
      ∀ a, b.handoffAttempt = some a → ((g).intervalView a.address).left = schedule.common.uMin := by
  classical
  cases b <;> simp [dispatchBoundaryInitialFlag, DispatchBoundary.handoffAttempt, DispatchAttempt.address]

variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))

include hscore in
/-- These are true support properties of the complete law, for every input measure. -/
theorem initialDispatchLaw_support (hc : Parameters.PrecorrectorCalibration c) (ρ : Measure E) :
    ∀ᵐ r ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ,
      r.2.length ≤ N ∧ r.1.1.prepared ∧
      ∀ a, r.1.1.handoffAttempt = some a → ((g).intervalView a.address).left = schedule.common.uMin := by
  have hlen : Measurable (fun r : R => r.2.length) := measurable_finiteList_length.comp measurable_snd
  have hp := (measurable_dispatchBoundaryPreparedFlag schedule shift hx0 hx1).comp
    (show Measurable (fun r : R => r.1.1) from measurable_fst.comp measurable_fst)
  have hi := (measurable_dispatchBoundaryInitialFlag schedule shift hx0 hx1).comp
    (show Measurable (fun r : R => r.1.1) from measurable_fst.comp measurable_fst)
  have hm : MeasurableSet {r : R | r.2.length ≤ N ∧ r.1.1.prepared ∧
      ∀ a, r.1.1.handoffAttempt = some a → ((g).intervalView a.address).left = schedule.common.uMin} := by
    simp only [← dispatchBoundaryPreparedFlag_iff, ← dispatchBoundaryInitialFlag_iff]
    exact (measurableSet_le hlen measurable_const).inter ((hp.eq_const true).setOf.inter (hi.eq_const true).setOf)
  apply (ae_map_iff (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore).aemeasurable hm).2
  apply ae_of_all
  intro q
  have hr := run_replies score (initialDispatchProgram schedule shift hx0 hx1 Cstar N q.2 q.1)
  refine ⟨initialDispatchProgram_replies_cap schedule shift hx0 hx1 Cstar N q.2 hc q.1 hr,
    (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N q.2 hr).prepared schedule shift hx0 hx1 Cstar N q.2, ?_⟩
  intro a ha
  exact initialDispatchProgram_handoff_left schedule shift hx0 hx1 Cstar N q.2 q.1 hr ha

include hscore in
theorem initialDispatchLaw_handoff (hc : Parameters.PrecorrectorCalibration c)
    (hWN : schedule.common.W ≤ N) (ρ : Measure E) :
    ∀ᵐ r ∂initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ, r.1.1.isHandoff := by
  have hh := (measurable_dispatchBoundaryHandoffFlag schedule shift hx0 hx1).comp
    (show Measurable (fun r : R => r.1.1) from measurable_fst.comp measurable_fst)
  have hm : MeasurableSet {r : R | r.1.1.isHandoff} := by
    simp only [← dispatchBoundaryHandoffFlag_iff]
    exact (hh.eq_const true).setOf
  apply (ae_map_iff (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore).aemeasurable hm).2
  apply ae_of_all
  intro q
  exact (initialDispatchProgram_handoff schedule shift hx0 hx1 Cstar N q.2 hc hWN q.1
    (run_replies score _)).1

end SqrtDiffusion.Algorithm
