import DiffusionLower.Companion.SeededHistoryPath
import DiffusionLower.Companion.SeededSourceKernel
import DiffusionLower.Companion.FiniteSeedHistory
import SqrtDiffusion.Algorithm.V3KLCap

/-!
# The fixed finite seed realizes the original complete analytical history

All exception metadata are retained in the history marginal. The corrector
randomness is the actual finite row array extended measurably by a default.
The joint law is derived from the public seed product, not postulated. Output
identification is separate from the reserved allowance carried by capRun.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace DiffusionLower.Companion.SeededHistoryLaw
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open SeededAdaptiveProgram CachedStateSimulation SeededSourceKernel ObservableControl

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched
variable (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (N : ℕ)

/-- Prefix-by-prefix identification, including every original metadata field. -/
theorem analyticalHistory_eq_build_prefix (seed : Seed T data sched)
    (n : ℕ) (hn : n ≤ nMax S) :
    FiniteSeedHistory.build (default : Rec S) (initRec S)
      (fun _ => sourceStep T data sched prior score N) n seed.1
      (fun i => seed.2 ⟨i, Nat.lt_of_lt_of_le i.isLt hn⟩) =
        fun j => analyticalHistory T data sched prior score N seed
          ⟨j.1, mem_Iic.mpr ((mem_Iic.mp j.2).trans hn)⟩ := by
  induction n with
  | zero =>
    funext j
    have hj : j.1 = 0 := by have := mem_Iic.mp j.2; omega
    change default = analyticalHistory T data sched prior score N seed ⟨j.1, _⟩
    have he : (⟨j.1, mem_Iic.mpr ((mem_Iic.mp j.2).trans hn)⟩ : Iic (nMax S)) =
        ⟨0, mem_Iic.mpr (Nat.zero_le _)⟩ := Subtype.ext hj
    rw [he, analyticalHistory_zero]
  | succ n ih =>
    have hn' : n ≤ nMax S := by omega
    change historyAppend (X := fun _ => Rec S) n
      (FiniteSeedHistory.build (default : Rec S) (initRec S)
        (fun _ => sourceStep T data sched prior score N) n seed.1
        (fun i => seed.2 ⟨i, Nat.lt_of_lt_of_le i.isLt hn'⟩))
      (if n = 0 then initRec S seed.1 else sourceStep T data sched prior score N
        (FiniteSeedHistory.last n (FiniteSeedHistory.build (default : Rec S) (initRec S)
          (fun _ => sourceStep T data sched prior score N) n seed.1
          (fun i => seed.2 ⟨i, Nat.lt_of_lt_of_le i.isLt hn'⟩)))
        (seed.2 ⟨n, by omega⟩)) = _
    rw [ih hn']
    funext j
    by_cases hj : j.1 ≤ n
    · have he := congrFun (historyAppend_prefix (X := fun _ => Rec S) n
        (fun j => analyticalHistory T data sched prior score N seed
          ⟨j.1, mem_Iic.mpr ((mem_Iic.mp j.2).trans hn')⟩)
        (if n = 0 then initRec S seed.1 else sourceStep T data sched prior score N
          (analyticalHistory T data sched prior score N seed ⟨n, mem_Iic.mpr hn'⟩)
          (seed.2 ⟨n, by omega⟩))) ⟨j.1, mem_Iic.mpr hj⟩
      exact he
    · have hlast : j.1 = n + 1 := by have := mem_Iic.mp j.2; omega
      have hjEq : j = ⟨n + 1, mem_Iic.mpr le_rfl⟩ := Subtype.ext hlast
      subst j
      rw [historyAppend_last]
      by_cases hn0 : n = 0
      · subst n
        simp only [ite_true]
        exact (analyticalHistory_init T data sched prior score N seed).symm
      · simp only [hn0, ite_false, FiniteSeedHistory.last]
        exact (analyticalHistory_succ T data sched prior score N seed n (by omega) (by omega)).symm

 theorem analyticalHistory_eq_build (seed : Seed T data sched) :
    analyticalHistory T data sched prior score N seed =
      FiniteSeedHistory.build (default : Rec S) (initRec S)
        (fun _ => sourceStep T data sched prior score N) (nMax S) seed.1 seed.2 := by
  simpa only using (analyticalHistory_eq_build_prefix T data sched prior score N seed (nMax S) le_rfl).symm

variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (hscore : Measurable (Function.uncurry score))

include hprior hscore in
 theorem measurable_analyticalHistory :
    Measurable (analyticalHistory T data sched prior score N) := by
  have h := FiniteSeedHistory.measurable_build (default : Rec S) (initRec S) (measurable_initRec S)
    (fun _ => sourceStep T data sched prior score N)
    (fun _ => measurable_sourceStep T data sched prior hprior score hscore N) (nMax S)
  convert h using 1
  funext seed
  exact analyticalHistory_eq_build T data sched prior score N seed

include hprior hscore in
 theorem analyticalHistory_law
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax) :
    (SeededAdaptiveProgram.seedLaw T data sched).map
      (analyticalHistory T data sched prior score N) =
        implLaw prior score N tf (corrKc T data sched score) := by
  let _ : ScoreMeasurable S score := ⟨hscore⟩
  let _ : SamplerHyp S prior score := ⟨hprior, hscore⟩
  have h := FiniteSeedHistory.build_law (default : Rec S) (initRec S) (measurable_initRec S)
    (fun _ => sourceStep T data sched prior score N)
    (fun _ => measurable_sourceStep T data sched prior hprior score hscore N)
    (stdGaussian (Pt S)) (rowLaw T data sched)
    (kap S prior score N tf (corrKc T data sched score) false)
    (fun _ => rfl)
    (fun n hist => by
      simp only [kap, Kernel.comap_apply]
      exact (sourceStep_law T data sched prior hprior score hscore N tf (lastRec (n + 1) hist)).symm)
    (nMax S)
  change _ = finiteHistoryLaw (X := fun _ => Rec S) (mu0 S) (kap S prior score N tf (corrKc T data sched score) false) (nMax S)
  rw [show analyticalHistory T data sched prior score N = fun seed =>
      FiniteSeedHistory.build (default : Rec S) (initRec S)
        (fun _ => sourceStep T data sched prior score N) (nMax S) seed.1 seed.2 from
      funext (analyticalHistory_eq_build T data sched prior score N)]
  exact h

/-- The actual finite seed array supplies both the history and corrector tape. -/
def jointLaw : Measure (RecHist S (nMax S) × (ℕ → CΩ T data sched)) :=
  (SeededAdaptiveProgram.seedLaw T data sched).map fun seed =>
    (analyticalHistory T data sched prior score N seed, correctorTape T data sched seed)

include hprior hscore in
 theorem jointLaw_isProbabilityMeasure : IsProbabilityMeasure (jointLaw T data sched prior score N) := by
  unfold jointLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (((measurable_analyticalHistory T data sched prior score N hprior hscore).prodMk
      (measurable_correctorTape T data sched)).aemeasurable)).mpr inferInstance

include hprior hscore in
 theorem jointLaw_history
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax) :
    (jointLaw T data sched prior score N).map Prod.fst =
      implLaw prior score N tf (corrKc T data sched score) := by
  rw [jointLaw, Measure.map_map measurable_fst
    ((measurable_analyticalHistory T data sched prior score N hprior hscore).prodMk
      (measurable_correctorTape T data sched))]
  exact analyticalHistory_law T data sched prior score N hprior hscore tf

/-- Literal output identity, including the original default-output branch. -/
theorem adaptive_output_eq_history (seed : Seed T data sched) :
    (run score (adaptiveProgram T data sched N seed)).1 =
      outFun (nMax S) (analyticalHistory T data sched prior score N seed) := by
  rw [adaptive_output_eq_source T data sched prior score N seed]
  rw [outFun_eq_recordOutput]
  unfold lastRec
  rw [analyticalHistory_coord_pos T data sched prior score N seed (nMax S) (by unfold nMax; omega) le_rfl]

include hprior hscore in
 theorem adaptive_output_law
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax) :
    (SeededAdaptiveProgram.seedLaw T data sched).map
      (fun seed => (run score (adaptiveProgram T data sched N seed)).1) =
        (implLaw prior score N tf (corrKc T data sched score)).map (outFun (nMax S)) := by
  rw [← analyticalHistory_law T data sched prior score N hprior hscore tf,
    Measure.map_map (@measurable_outFun S (nMax S))
      (measurable_analyticalHistory T data sched prior score N hprior hscore)]
  congr 1
  funext seed
  exact adaptive_output_eq_history T data sched prior score N seed

end DiffusionLower.Companion.SeededHistoryLaw
