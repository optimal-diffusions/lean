import SqrtDiffusion.Algorithm.Execution.CorrectorDriftMeasurable

/-! # Exact physical-score identification of the source transformed drift -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Set MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior]

def correctorUnclippedDrift (sigma : ℝ) (x : E) : E :=
  Real.exp (-eta * correctorInverseClock eta sigma) •
    ((1 + eta) • (Channel.posteriorMean prior (correctorQueryTime s eta sigma)
      (correctorQueryPoint hJ s h eta z m stored sigma x) -
      correctorGuidingMean hJ s h eta z m stored (correctorQueryTime s eta sigma)))

/-- Exact Tweedie normalization identifies the one physical instruction. -/
theorem run_correctorDriftCore_exact (sigma : ℝ) (x : E) :
    (run (exactVarianceScore prior) (correctorDriftCore hJ s h eta R z m stored sigma x)).1 =
      Real.exp (-eta * correctorInverseClock eta sigma) • correctorClip R
        ((1 + eta) • (Channel.posteriorMean prior (correctorQueryTime s eta sigma)
          (correctorQueryPoint hJ s h eta z m stored sigma x) -
          correctorGuidingMean hJ s h eta z m stored (correctorQueryTime s eta sigma))) := by
  simp only [run_correctorDriftCore, Oracle.ScoreEvaluation.evaluate_eq, normalizedField_exactVarianceScore]
  rfl

theorem run_correctorDriftCore_scaled_clip (sigma : ℝ) (x : E) :
    (run (exactVarianceScore prior) (correctorDriftCore hJ s h eta R z m stored sigma x)).1 =
      correctorClip (Real.exp (-eta * correctorInverseClock eta sigma) * R)
        (correctorUnclippedDrift hJ s h eta z m stored prior sigma x) := by
  rw [run_correctorDriftCore_exact, correctorUnclippedDrift, correctorClip_pos_smul (Real.exp_pos _)]

theorem run_correctorDriftProgram_exact {sigma : ℝ} (hsigma : sigma ∈ Icc 0 (correctorClock eta h)) (x : E) :
    (run (exactVarianceScore prior) (correctorDriftProgram hJ s h eta R z m stored sigma x)).1 =
      correctorClip (Real.exp (-eta * correctorInverseClock eta sigma) * R)
        (correctorUnclippedDrift hJ s h eta z m stored prior sigma x) := by
  rw [correctorDriftProgram, ite_eq_left hsigma]
  exact run_correctorDriftCore_scaled_clip hJ s h eta R z m stored prior sigma x

omit [IsFiniteMeasure prior] in
theorem correctorQueryTime_mem (heta : 0 < eta) {sigma : ℝ}
    (hsigma : sigma ∈ Icc 0 (correctorClock eta h)) : correctorQueryTime s eta sigma ∈ Icc s (s + h) := by
  have ht := (correctorInverseClock_mem_iff heta hsigma.1).mp hsigma
  exact ⟨le_add_of_nonneg_right ht.1, by dsimp [correctorQueryTime]; linarith [ht.2]⟩

/-- No extra moment or geometric assumption is needed for the canonical measurable adapter. -/
theorem measurable_exact_correctorDriftProgram [IsProbabilityMeasure prior]
    {α : Type v} [MeasurableSpace α] {z m x : α → E} {stored : α → CorrectorStored J ι} {sigma : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hx : Measurable x) (hp : Measurable stored) (hs : Measurable sigma) :
    Measurable (fun p => run (exactVarianceScore prior)
      (correctorDriftProgram hJ s h eta R (z p) (m p) (stored p) (sigma p) (x p))) :=
  measurable_correctorDriftProgram_run hJ s h eta R hz hm hx hp hs _ (measurable_exactVarianceScore prior)

end SqrtDiffusion.Algorithm.Execution
