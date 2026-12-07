import SqrtDiffusion.Algorithm.Execution.CorrectorQueryDomain

/-! # Original-address corrector input consumers

These consume actual stored outputs. A rejected coarse pre-corrector cannot
issue a corrector query. No bounded-drift simulator, sample, target law, complete
local allowance or global accuracy theorem is supplied by this adapter.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram Predictor Set MeasureTheory
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
local notation "E" => ExactControllerValue data
local notation "J" => schedule.common.J

def exactFineCorrectorDriftProgram (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) (sigma : ℝ) (x : E) : ScoreProgram (Fin data.d) E :=
  let cell := (exactGrid schedule shift hx0 hx1).intervalView v.val
  correctorDriftProgram schedule.common.two_le_J cell.left cell.length schedule.eta (schedule.clipRadius cell.length)
    z out.1 (.inl out.2) sigma x

def exactCoarseCorrectorDriftProgram (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (sigma : ℝ) (x : E) : ScoreProgram (Fin data.d) E :=
  let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
  if out.2.2.1 then
    correctorDriftProgram schedule.common.two_le_J cell.left cell.length schedule.eta (schedule.clipRadius cell.length)
      z out.1.cache (.inr out.2.2.2.1) sigma x else .done 0

def exactFineCorrectorReturn (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) (x : E) : E :=
  let cell := (exactGrid schedule shift hx0 hx1).intervalView v.val
  correctorReturn schedule.common.two_le_J cell.left cell.length schedule.eta z out.1 (.inl out.2) x

/-- A pure affine return formula; only prepared data are used by the source. -/
def exactCoarseCorrectorReturn (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (x : E) : E :=
  let cell := exactCoarsePrefixCell schedule shift hx0 hx1 v
  correctorReturn schedule.common.two_le_J cell.left cell.length schedule.eta z out.1.cache (.inr out.2.2.2.1) x

theorem exactFineCorrector_one_call (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) {sigma : ℝ} (x : E)
    (hs : sigma ∈ Icc 0 (correctorClock schedule.eta ((exactGrid schedule shift hx0 hx1).intervalView v.val).length)) :
    ExactCalls 1 (exactFineCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) := by
  rw [exactFineCorrectorDriftProgram, correctorDriftProgram, ite_eq_left hs]
  exact correctorDriftCore_exactCalls _ _ _ _ _ _ _ _ _ _

theorem exactCoarseCorrector_one_call (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (hp : out.2.2.1 = true) {sigma : ℝ} (x : E)
    (hs : sigma ∈ Icc 0 (correctorClock schedule.eta (exactCoarsePrefixCell schedule shift hx0 hx1 v).length)) :
    ExactCalls 1 (exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) := by
  simp only [exactCoarseCorrectorDriftProgram, hp, ↓reduceIte]
  rw [correctorDriftProgram, ite_eq_left hs]
  exact correctorDriftCore_exactCalls _ _ _ _ _ _ _ _ _ _

theorem exactCoarseCorrector_rejected (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (hp : out.2.2.1 = false) (sigma : ℝ) (x : E) :
    exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x = .done 0 := by
  simp only [exactCoarseCorrectorDriftProgram, hp, Bool.false_eq_true, ↓reduceIte]

theorem exactFineCorrector_query_domain (v : ExactFinePredictorAddress schedule shift hx0 hx1)
    (z : E) (out : E × FineStored J (Fin data.d)) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactFineCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) value trace)
    (e : ScoreEvent (Fin data.d)) (he : e ∈ trace) :
    e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧ e.1.variance ∈ Icc data.delta schedule.common.T := by
  obtain ⟨hs, _, _, hend⟩ := exactFineCorrector_geometry schedule shift hx0 hx1 v
  have ht := correctorDriftProgram_replies_query_time schedule.common.two_le_J _ _ _ _ z out.1 (.inl out.2)
    schedule.eta_pos sigma x hr e he
  have hu := And.intro (hs.trans ht.1) (ht.2.trans hend)
  exact ⟨hu, schedule.common.noiseVariance_mem hu⟩

theorem exactCoarseCorrector_query_domain (v : ExactCoarsePrefixAddress schedule shift hx0 hx1)
    (z : E) (out : CoarsePreparedResult J (Fin data.d)) (sigma : ℝ) (x : E)
    {value : E} {trace : List (ScoreEvent (Fin data.d))}
    (hr : Replies (exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 v z out sigma x) value trace)
    (e : ScoreEvent (Fin data.d)) (he : e ∈ trace) :
    e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧ e.1.variance ∈ Icc data.delta schedule.common.T := by
  by_cases hp : out.2.2.1 = true
  · simp only [exactCoarseCorrectorDriftProgram, hp, ↓reduceIte] at hr
    obtain ⟨hs, _, _, hend⟩ := exactCoarseCorrector_geometry schedule shift hx0 hx1 v
    have ht := correctorDriftProgram_replies_query_time schedule.common.two_le_J _ _ _ _ z out.1.cache
      (.inr out.2.2.2.1) schedule.eta_pos sigma x hr e he
    have hu := And.intro (hs.trans ht.1) (ht.2.trans hend)
    exact ⟨hu, schedule.common.noiseVariance_mem hu⟩
  · simp only [exactCoarseCorrectorDriftProgram, hp] at hr
    obtain ⟨_, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp at he

theorem exactFineCorrector_scales (hc : Parameters.FullReservationCalibration c)
    (v : ExactFinePredictorAddress schedule shift hx0 hx1) :
    let h := ((exactGrid schedule shift hx0 hx1).intervalView v.val).length
    0 < correctorClock schedule.eta h ∧ correctorClock schedule.eta h ≤ 2 * h ∧
      (schedule.clipRadius h) ^ 2 * h / schedule.eta ≤ c.Cclip ^ 2 / schedule.common.L2 ^ 4 ∧
      (schedule.clipRadius h) ^ 2 * correctorClock schedule.eta h / schedule.eta ≤
        2 * c.Cclip ^ 2 / schedule.common.L2 ^ 4 ∧
      (schedule.clipRadius h) ^ 2 * correctorClock schedule.eta h / schedule.eta ≤ 2 * c.Cclip ^ 2 := by
  obtain ⟨_, hh, hhi, _⟩ := exactFineCorrector_geometry schedule shift hx0 hx1 v
  exact ⟨(schedule.corrector_clock_bound hc hh hhi).1, (schedule.corrector_clock_bound hc hh hhi).2,
    schedule.corrector_radius_step_bound hh, schedule.corrector_radius_clock_bound hc hh hhi,
    schedule.corrector_radius_clock_absolute hc hh hhi⟩

theorem exactCoarseCorrector_scales (hc : Parameters.FullReservationCalibration c)
    (v : ExactCoarsePrefixAddress schedule shift hx0 hx1) :
    let h := (exactCoarsePrefixCell schedule shift hx0 hx1 v).length
    0 < correctorClock schedule.eta h ∧ correctorClock schedule.eta h ≤ 2 * h ∧
      (schedule.clipRadius h) ^ 2 * h / schedule.eta ≤ c.Cclip ^ 2 / schedule.common.L2 ^ 4 ∧
      (schedule.clipRadius h) ^ 2 * correctorClock schedule.eta h / schedule.eta ≤
        2 * c.Cclip ^ 2 / schedule.common.L2 ^ 4 ∧
      (schedule.clipRadius h) ^ 2 * correctorClock schedule.eta h / schedule.eta ≤ 2 * c.Cclip ^ 2 := by
  obtain ⟨_, hh, hhi, _⟩ := exactCoarseCorrector_geometry schedule shift hx0 hx1 v
  exact ⟨(schedule.corrector_clock_bound hc hh hhi).1, (schedule.corrector_clock_bound hc hh hhi).2,
    schedule.corrector_radius_step_bound hh, schedule.corrector_radius_clock_bound hc hh hhi,
    schedule.corrector_radius_clock_absolute hc hh hhi⟩

end SqrtDiffusion.Algorithm
