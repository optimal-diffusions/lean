import DiffusionLower.Revision20261203.PreprocessingBackgroundLedger
import DiffusionLower.Model.Basic

/-! Actual clean versus terminal-variance training data, not a change to
the target distribution or to what the sampler conditions on. -/

open MeasureTheory Set SqrtDiffusion ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

inductive TrainingKind where
  | clean
  | endpoint

def diffusionObservation {d : ℕ} (kind : TrainingKind) (δ : ℝ)
    (prior : Measure (Euc d)) : Measure (Euc d) :=
  match kind with
  | .clean => prior
  | .endpoint => smoothed prior δ

instance {d : ℕ} (kind : TrainingKind) (δ : ℝ) (P : Measure (Euc d))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (diffusionObservation kind δ P) := by
  cases kind
  · exact inferInstanceAs (IsProbabilityMeasure P)
  · exact isProbabilityMeasure_smoothed P δ

theorem diffusionObservation_mixture {d : ℕ} (kind : TrainingKind) (δ : ℝ)
    (base hidden : Measure (Euc d)) [IsFiniteMeasure base] [IsFiniteMeasure hidden]
    {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    diffusionObservation kind δ (p • base + q • hidden) =
      p • diffusionObservation kind δ base + q • diffusionObservation kind δ hidden := by
  cases kind
  · rfl
  · let _ : IsFiniteMeasure (p • base) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top hp.lt_top (measure_lt_top base _)⟩
    let _ : IsFiniteMeasure (q • hidden) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top hq.lt_top (measure_lt_top hidden _)⟩
    have hf : Measurable (fun z : Euc d × Euc d => z.1 + Real.sqrt δ • z.2) := by fun_prop
    simp only [diffusionObservation,smoothed,Measure.add_prod,Measure.prod_smul_left,
      Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable]

/-- The actual sublaw obtained by restricting all independent clean or
Gaussian-noised training records to their public latent mixture component. -/
theorem clean_or_smoothed_public_training_sublaw {d : ℕ} (kind : TrainingKind) (δ : ℝ)
    (N : ℕ) (base hidden : Measure (Euc d))
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden]
    {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    p^N • trainingLaw N (diffusionObservation kind δ base) ≤
      trainingLaw N (diffusionObservation kind δ (p • base + q • hidden)) := by
  rw [diffusionObservation_mixture kind δ base hidden hp hq]
  exact training_public_sublaw_le N _ _ hp hq

/-- Apply the one-event conditional risk ledger directly to the same
clean-or-smoothed observation laws and the actual Gaussian terminal law. -/
theorem diffusion_all_background_event_ledger {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (kind : TrainingKind) (δ : ℝ) (base hidden : Measure (Euc d))
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden]
    {p q : ℝ≥0∞} (hp : p ≠ ∞) (hp0 : p ≠ 0) (hq : q ≠ ∞)
    (hMass : p+q=1) (A : PreprocessingKernels N (Euc d) S (Euc d))
    {E : Set (Euc d)} (hE : MeasurableSet E) {τ : ℝ≥0∞} :
    let prior := p • base + q • hidden
    let _ : IsProbabilityMeasure prior := ⟨by
      simp only [prior,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact hMass⟩
    let _ : IsProbabilityMeasure (smoothed prior δ) := isProbabilityMeasure_smoothed prior δ
    conditionalTVRisk N (diffusionObservation kind δ prior) A (smoothed prior δ) ≤ τ →
    smoothed prior δ E ≤ conditionalRisk N (diffusionObservation kind δ base) A
      (fun ds => A.fresh ds E) + τ/p^N := by
  intro prior hP hT hRisk
  have hObs : diffusionObservation kind δ prior =
      p • diffusionObservation kind δ base + q • diffusionObservation kind δ hidden :=
    diffusionObservation_mixture kind δ base hidden hp hq
  rw [hObs] at hRisk
  exact all_background_event_ledger N _ _ hp hp0 hq A (smoothed prior δ) hE hRisk

end
end DiffusionLower.Revision20261203
