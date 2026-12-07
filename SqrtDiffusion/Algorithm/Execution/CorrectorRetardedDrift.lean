import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedGuide
import SqrtDiffusion.Algorithm.Execution.CorrectorGuide
import SqrtDiffusion.Algorithm.Execution.CorrectorDriftMeasurable

/-! # One physical score instruction for the bounded drift along the guiding trajectory

The guide is the unlagged guiding trajectory `eq:guiding-trajectory`, `correctorGuide`,
read at the physical time `s + τ`, and the guiding mean is `correctorGuidingMean`.  Both
use only stored data. No simulator law, weak-solution identity, or arithmetic complexity
of evaluating the guide is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open ScoreProgram Set MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)

def queryPoint (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) : E :=
  correctorGuide hJ s h eta z m stored (s + correctorInverseClock eta sigma) +
    Real.exp (-eta * correctorInverseClock eta sigma) • x

def driftQuery (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) :
    Oracle.ScoreEvaluation (ι := ι) :=
  ⟨correctorQueryTime s eta sigma, queryPoint hJ s h eta z m stored sigma x⟩

def driftReply (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (y : E) : E :=
  Real.exp (-eta * correctorInverseClock eta sigma) • correctorClip R
    ((1 + eta) • (y - correctorGuidingMean hJ s h eta z m stored
      (s + correctorInverseClock eta sigma)))

def driftCore (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) : ScoreProgram ι E :=
  (normalizedAsk (driftQuery hJ s h eta z m stored sigma x)).map
    (driftReply hJ s h eta R z m stored sigma)

def driftProgram (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) : ScoreProgram ι E :=
  if sigma ∈ Icc 0 (correctorClock eta h) then
    driftCore hJ s h eta R z m stored sigma x else .done 0

theorem driftCore_exactCalls (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) :
    ExactCalls 1 (driftCore hJ s h eta R z m stored sigma x) :=
  (normalizedAsk_exactCalls _).map _

theorem driftProgram_exactCalls (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) :
    ExactCalls (if sigma ∈ Icc 0 (correctorClock eta h) then 1 else 0)
      (driftProgram hJ s h eta R z m stored sigma x) := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h)
  · simpa only [driftProgram, ite_eq_left hs] using driftCore_exactCalls hJ s h eta R z m stored sigma x
  · simpa only [driftProgram, ite_eq_right hs] using ExactCalls.done (0 : E)

theorem run_driftCore (score : ℝ → E → E) (z m : E) (stored : CorrectorStored J ι)
    (sigma : ℝ) (x : E) :
    run score (driftCore hJ s h eta R z m stored sigma x) =
      let q := driftQuery hJ s h eta z m stored sigma x
      (driftReply hJ s h eta R z m stored sigma (q.evaluate score),
        [(q, score q.variance q.physicalPoint)]) := rfl

theorem run_driftProgram (score : ℝ → E → E) (z m : E) (stored : CorrectorStored J ι)
    (sigma : ℝ) (x : E) :
    run score (driftProgram hJ s h eta R z m stored sigma x) =
      if sigma ∈ Icc 0 (correctorClock eta h) then
        run score (driftCore hJ s h eta R z m stored sigma x) else (0, []) := by
  by_cases hs : sigma ∈ Icc 0 (correctorClock eta h) <;>
    simp only [driftProgram, hs, ↓reduceIte, run]

theorem norm_driftReply_le (hR : 0 ≤ R) (z m : E) (stored : CorrectorStored J ι)
    (sigma : ℝ) (y : E) :
    ‖driftReply hJ s h eta R z m stored sigma y‖ ≤
      Real.exp (-eta * correctorInverseClock eta sigma) * R := by
  rw [driftReply, norm_smul_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_correctorClip_le hR _) (Real.exp_pos _).le

theorem norm_run_driftProgram_le (heta : 0 < eta) (hR : 0 ≤ R)
    (score : ℝ → E → E) (z m : E) (stored : CorrectorStored J ι) (sigma : ℝ) (x : E) :
    ‖(run score (driftProgram hJ s h eta R z m stored sigma x)).1‖ ≤ R := by
  rw [run_driftProgram]
  split_ifs with hs
  · exact (norm_driftReply_le hJ s h eta R hR z m stored sigma _).trans
      (correctorScale_mul_radius_le eta R heta hR hs.1)
  · simpa using hR

variable {α : Type v} [MeasurableSpace α]
variable {z m x : α → EuclideanSpace ℝ ι} {stored : α → CorrectorStored J ι} {sigma : α → ℝ}

theorem measurable_queryPoint (hz : Measurable z) (hm : Measurable m)
    (hx : Measurable x) (hp : Measurable stored) (hs : Measurable sigma) :
    Measurable (fun p => queryPoint hJ s h eta (z p) (m p) (stored p) (sigma p) (x p)) := by
  have ht := (measurable_correctorInverseClock eta).comp hs
  exact (measurable_correctorGuide hJ s h eta hz hm hp (ht.const_add s)).add
    ((ht.const_mul (-eta)).exp.smul hx)

theorem measurable_driftReply (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hs : Measurable sigma) {y : α → E} (hy : Measurable y) :
    Measurable (fun p => driftReply hJ s h eta R (z p) (m p) (stored p) (sigma p) (y p)) := by
  have ht := (measurable_correctorInverseClock eta).comp hs
  exact (ht.const_mul (-eta)).exp.smul
    (measurable_correctorClip measurable_const
      ((hy.sub (measurable_correctorGuidingMean hJ s h eta hz hm hp
        (ht.const_add s))).const_smul (1 + eta)))

theorem measurable_driftProgram_result (hz : Measurable z) (hm : Measurable m)
    (hx : Measurable x) (hp : Measurable stored) (hs : Measurable sigma)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p => (run score
      (driftProgram hJ s h eta R (z p) (m p) (stored p) (sigma p) (x p))).1) := by
  simp only [run_driftProgram, apply_ite Prod.fst, run_driftCore, Oracle.ScoreEvaluation.evaluate_eq]
  exact (measurable_driftReply hJ s h eta R hz hm hp hs
    ((Oracle.measurable_normalizedField hscore).comp
      ((measurable_const.add ((measurable_correctorInverseClock eta).comp hs)).prodMk
        (measurable_queryPoint hJ s h eta hz hm hx hp hs)))).ite
    (measurableSet_Icc.preimage hs) measurable_const

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
