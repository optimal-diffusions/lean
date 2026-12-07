import SqrtDiffusion.Algorithm.Execution.DispatchHistoryLaw
import SqrtDiffusion.Algorithm.Execution.InitializationTransfer

/-! # The complete initialized dispatch law and lossless input recovery -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory InformationTheory Execution ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
local notation "E" => ExactControllerValue data
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "S" => DispatchSeedTape schedule shift hx0 hx1

def initialDispatchRun (q : E × S) : R :=
  run score (initialDispatchProgram schedule shift hx0 hx1 Cstar N q.2 q.1)

def initialDispatchLaw (ρ : Measure E) : Measure R :=
  (ρ.prod (dispatchTapeLaw schedule shift hx0 hx1)).map
    (initialDispatchRun schedule shift hx0 hx1 Cstar N score)

include hscore in
/-- Exact measurable-event preimage, on the actual run including all raw answers. -/
theorem initialDispatchLaw_apply (ρ : Measure E) (B : Set R) (hB : MeasurableSet B) :
    initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ B =
      (ρ.prod (dispatchTapeLaw schedule shift hx0 hx1))
        (initialDispatchRun schedule shift hx0 hx1 Cstar N score ⁻¹' B) :=
  Measure.map_apply (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore) hB

include hscore in
theorem initialDispatchLaw_probability (ρ : Measure E) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore).aemeasurable).mpr inferInstance

/-- Independently fresh retries also give the law for every initialization distribution. -/
def initialFreshDispatchKernel : Kernel E R :=
  (freshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore
    (exactControllerInitial schedule shift hx0 hx1 (0 : E)).pending).comap
      (fun z => (exactControllerInitial schedule shift hx0 hx1 z).memory)
      (measurable_dispatchMemory measurable_const measurable_id measurable_const measurable_const
        measurable_const measurable_const)

instance initialFreshDispatchKernel_markov :
    IsMarkovKernel (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore) := by
  unfold initialFreshDispatchKernel
  infer_instance

theorem initialDispatchLaw_eq_fresh (ρ : Measure E) :
    initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ =
      ρ.bind (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore) := by
  have hf : Measurable (initialDispatchRun schedule shift hx0 hx1 Cstar N score) :=
    measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore
  rw [initialDispatchLaw, dispatch_prod_map ρ _ _ hf]
  congr 1
  funext z
  exact initialDispatchTape_eq_fresh schedule shift hx0 hx1 Cstar N score hscore z

/-- No extra copy of the input is added: recover it from the actual final memory. -/
def dispatchRecordInitialValue (r : R) : E := r.1.1.state.memory.value

theorem measurable_dispatchRecordInitialValue :
    Measurable (dispatchRecordInitialValue schedule shift hx0 hx1) :=
  measurable_dispatchMemory_value.comp (measurable_dispatchBoundary_memory.comp
    (measurable_fst.comp measurable_fst))

theorem initialDispatchRun_recover (q : E × S) :
    dispatchRecordInitialValue schedule shift hx0 hx1
      (initialDispatchRun schedule shift hx0 hx1 Cstar N score q) = q.1 :=
  (dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N q.2
    (run_replies score (initialDispatchProgram schedule shift hx0 hx1 Cstar N q.2 q.1))).unchanged
      schedule shift hx0 hx1 Cstar N q.2 |>.2.1

include hscore in
theorem initialDispatchLaw_recover (ρ : Measure E) :
    (initialDispatchLaw schedule shift hx0 hx1 Cstar N score ρ).map
      (dispatchRecordInitialValue schedule shift hx0 hx1) = ρ := by
  have hf : Measurable (initialDispatchRun schedule shift hx0 hx1 Cstar N score) :=
    measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore
  rw [initialDispatchLaw, Measure.map_map (measurable_dispatchRecordInitialValue schedule shift hx0 hx1) hf]
  have he : (dispatchRecordInitialValue schedule shift hx0 hx1 ∘
      initialDispatchRun schedule shift hx0 hx1 Cstar N score) = Prod.fst := by
    funext q
    exact initialDispatchRun_recover schedule shift hx0 hx1 Cstar N score q
  rw [he, Measure.map_fst_prod, measure_univ, one_smul]

include hscore in
/-- The full retained record loses none of the initialization entropy, even when it is infinite. -/
theorem initialDispatchLaw_klDiv_eq (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (initialDispatchLaw schedule shift hx0 hx1 Cstar N score P)
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N score Q) = klDiv P Q := by
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore P
  let := initialDispatchLaw_probability schedule shift hx0 hx1 Cstar N score hscore Q
  apply le_antisymm
  · exact initialization_klDiv_prod_map_le P Q (dispatchTapeLaw schedule shift hx0 hx1) _
      (measurable_initialDispatchRun schedule shift hx0 hx1 Cstar N score hscore)
  · have h := klDiv_map_le (initialDispatchLaw schedule shift hx0 hx1 Cstar N score P)
      (initialDispatchLaw schedule shift hx0 hx1 Cstar N score Q)
      (measurable_dispatchRecordInitialValue schedule shift hx0 hx1)
    rw [initialDispatchLaw_recover schedule shift hx0 hx1 Cstar N score hscore P,
      initialDispatchLaw_recover schedule shift hx0 hx1 Cstar N score hscore Q] at h
    exact h

end SqrtDiffusion.Algorithm
