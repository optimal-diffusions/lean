import SqrtDiffusion.CurrentUpper.SourceRecordedSupport
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Packing the actual source recording loses no information: the selected
level is recovered from the incoming state and bank on both actual laws. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
variable (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hs : Measurable (Function.uncurry score))
variable (mu : Measure (State N (EuclideanSpace ℝ (Fin d)))) [IsProbabilityMeasure mu]
variable (C D : (i : ℕ) → Kernel
  (History N J (EuclideanSpace ℝ (Fin d)) (SourceAugmentedNoise d J q (c.Jp*c.m)) i×Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))) (State N (EuclideanSpace ℝ (Fin d))))
variable [∀i,IsMarkovKernel (C i)] [∀i,IsMarkovKernel (D i)]

include C in
set_option maxHeartbeats 400000 in
theorem sourceRecording_recovery_ae (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    ∀ᵐh ∂sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n,
      sourceRecoverRecorded c score n (sourceRetainRecorded 0 n h)=h:=by
  intro row
  have H:=sourceRecording_selected_ae (d:=d) (N:=N) (J:=J) (q:=q) c hab hN score hs mu C n
  filter_upwards [H] with h hh
  exact sourceRecoverRecorded_retain (d:=d) (N:=N) (J:=J) (q:=q) c score n h hh

include C in
theorem sourceRecording_recovered_law (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    ((sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n).map (sourceRetainRecorded 0 n)).map
      (sourceRecoverRecorded c score n)=sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n:=by
  intro row
  rw [Measure.map_map (measurable_sourceRecoverRecorded c hab hN score hs n) (measurable_sourceRetainRecorded 0 n)]
  calc
    _=(sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n).map id:=
      Measure.map_congr (sourceRecording_recovery_ae c hab hN score hs mu C n)
    _=_:=Measure.map_id

include C D in
theorem sourceRecording_packed_KL_eq (n : ℕ) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    let P:=sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) C n
    let Q:=sharedRecordingLaw mu (liftedRecording row.fst row.condKernel 0) D n
    klDiv (P.map (sourceRetainRecorded 0 n)) (Q.map (sourceRetainRecorded 0 n))=klDiv P Q:=by
  intro row P Q
  apply le_antisymm (klDiv_map_le P Q (measurable_sourceRetainRecorded 0 n))
  have H:=klDiv_map_le (P.map (sourceRetainRecorded 0 n)) (Q.map (sourceRetainRecorded 0 n))
    (measurable_sourceRecoverRecorded c hab hN score hs n)
  rw [sourceRecording_recovered_law c hab hN score hs mu C n,
    sourceRecording_recovered_law c hab hN score hs mu D n] at H
  exact H

end SqrtDiffusion.CurrentUpper
