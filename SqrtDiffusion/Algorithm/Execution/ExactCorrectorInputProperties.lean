import SqrtDiffusion.Algorithm.Execution.ExactCorrectorInputExecution
import SqrtDiffusion.Algorithm.Execution.CorrectorGuidePieces

/-! # Full-data and actual-output properties of the source corrector adapter -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram Predictor Set MeasureTheory
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
local notation "E" => ExactControllerValue data
local notation "J" => schedule.common.J

theorem exactFineCorrector_actual_guide (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (score : ℝ → E → E) (u : ℝ) :
    let cell := (exactGrid schedule shift hx0 hx1).intervalView v.val
    let out := (run score (exactFinePredictorProgram schedule shift hx0 hx1 v z)).1
    correctorGuide schedule.common.two_le_J cell.left cell.length schedule.eta z out.1 (.inl out.2) u =
      directFineFieldPredictor schedule.common.two_le_J cell.left cell.length z (Oracle.normalizedField score) u -
        (1 - Real.exp (-schedule.eta * (u - cell.left))) • (z - Oracle.normalizedField score cell.left z) :=
  run_finePredictor_guide _ _ _ _ _ _ _

theorem exactCoarseCorrector_actual_guide (Cstar : ℝ) (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (g0 g1 : Fin J → E) (gs : Fin J → Posterior.HullIndex J → Fin J → E)
    (score : ℝ → E → E) (u : ℝ)
    (hp : (run score (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar v z g0 g1 gs)).1.2.2.1 = true) :
    let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
    let out := (run score (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar v z g0 g1 gs)).1
    correctorGuide schedule.common.two_le_J cell.left cell.length schedule.eta z out.1.cache (.inr out.2.2.2.1) u =
      directCoarseFieldPredictor schedule.common.two_le_J cell.left cell.length z (Oracle.normalizedField score) u -
        (1 - Real.exp (-schedule.eta * (u - cell.left))) • (z - Oracle.normalizedField score cell.left z) :=
  run_coarsePrecorrector_guide _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp

theorem exactFineCorrector_replies_norm (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactFineCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) value trace) :
    ‖value‖ ≤ schedule.clipRadius ((exactGrid schedule shift hx0 hx1).intervalView v.val).length :=
  correctorDriftProgram_replies_norm _ _ _ _ _ _ _ _ schedule.eta_pos (schedule.clipRadius_pos _).le _ _ hr

theorem exactCoarseCorrector_replies_norm (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) value trace) :
    ‖value‖ ≤ schedule.clipRadius (exactCoarsePrefixCell schedule shift hx0 hx1 v).length := by
  by_cases hp : out.2.2.1 = true
  · simp only [exactCoarseCorrectorDriftProgram, hp, ↓reduceIte] at hr
    exact correctorDriftProgram_replies_norm _ _ _ _ _ _ _ _ schedule.eta_pos (schedule.clipRadius_pos _).le _ _ hr
  · simp only [exactCoarseCorrectorDriftProgram, hp] at hr
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    simpa only [norm_zero] using (schedule.clipRadius_pos (exactCoarsePrefixCell schedule shift hx0 hx1 v).length).le

variable (prior : Measure (ExactControllerValue data)) [IsFiniteMeasure prior]

theorem exactFineCorrector_exact_formula (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) {sigma : ℝ} (x : E)
    (hs : sigma ∈ Icc 0 (correctorClock schedule.eta ((exactGrid schedule shift hx0 hx1).intervalView v.val).length)) :
    let cell := (exactGrid schedule shift hx0 hx1).intervalView v.val
    (run (exactVarianceScore prior) (exactFineCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x)).1 =
      correctorClip (Real.exp (-schedule.eta * correctorInverseClock schedule.eta sigma) * schedule.clipRadius cell.length)
        (correctorUnclippedDrift schedule.common.two_le_J cell.left cell.length schedule.eta z out.1 (.inl out.2) prior sigma x) :=
  run_correctorDriftProgram_exact _ _ _ _ _ _ _ _ prior hs x

theorem exactCoarseCorrector_exact_formula (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (hp : out.2.2.1 = true) {sigma : ℝ} (x : E)
    (hs : sigma ∈ Icc 0 (correctorClock schedule.eta (exactCoarsePrefixCell schedule shift hx0 hx1 v).length)) :
    let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
    (run (exactVarianceScore prior) (exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x)).1 =
      correctorClip (Real.exp (-schedule.eta * correctorInverseClock schedule.eta sigma) * schedule.clipRadius cell.length)
        (correctorUnclippedDrift schedule.common.two_le_J cell.left cell.length schedule.eta z out.1.cache
          (.inr out.2.2.2.1) prior sigma x) := by
  simp only [exactCoarseCorrectorDriftProgram, hp, ↓reduceIte]
  exact run_correctorDriftProgram_exact _ _ _ _ _ _ _ _ prior hs x

variable {α : Type*} [MeasurableSpace α]

omit [IsFiniteMeasure prior] in
theorem measurable_exactFineCorrector_run (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {z x : α → E} {out : α → E × FineStored J (Fin data.d)} {sigma : α → ℝ}
    (hz : Measurable z) (hx : Measurable x) (ho : Measurable out) (hs : Measurable sigma) :
    Measurable (fun p => run score (exactFineCorrectorDriftProgram schedule shift hx0 hx1 v (z p) (out p) (sigma p) (x p))) :=
  measurable_correctorDriftProgram_run _ _ _ _ _ hz ho.fst hx (measurable_inl.comp ho.snd) hs score hscore

omit [IsFiniteMeasure prior] in
theorem measurable_exactCoarseCorrector_run (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {z x : α → E} {out : α → CoarsePreparedResult J (Fin data.d)} {sigma : α → ℝ}
    (hz : Measurable z) (hx : Measurable x) (ho : Measurable out) (hs : Measurable sigma) :
    Measurable (fun p => run score (exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v (z p) (out p) (sigma p) (x p))) := by
  let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
  have hcore := measurable_correctorDriftProgram_run schedule.common.two_le_J cell.left cell.length
    schedule.eta (schedule.clipRadius cell.length) hz (measurable_coarsePrefixCache.comp ho.fst) hx
    (measurable_inr.comp ho.snd.snd.snd.fst) hs score hscore
  have hguard : MeasurableSet {p | (out p).2.2.1 = true} := (measurableSet_singleton true).preimage ho.snd.snd.fst
  have hm := @Measurable.ite _ _ _ _ _ _ _ (fun _ => Classical.propDecidable _) hguard hcore
    (measurable_const (a := ((0 : E), ([] : List (ScoreEvent (Fin data.d))))))
  convert hm using 1
  funext p
  dsimp only [Function.comp_def, exactCoarseCorrectorDriftProgram, cell]
  split <;> rfl

end SqrtDiffusion.Algorithm
