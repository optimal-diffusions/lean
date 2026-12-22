import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import SqrtDiffusion.Probability.TotalVariation
import SqrtDiffusion.Probability.Hellinger

/-! Two-stage conditional-risk model for Remark 3.8/A.7, and the exact
all-background mass factor used in (A.18). Data and saved state are
retained jointly; then the fresh output kernel uses fresh randomness. -/

open MeasureTheory Set SqrtDiffusion ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {X Y S Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace Z]

/-- Independent `N`-sample training law. The one-observation law is the clean
prior, or its (already Gaussian-noised) terminal distribution. -/
def trainingLaw (N : ℕ) (P : Measure X) : Measure (Fin N → X) :=
  Measure.pi (fun _ => P)

instance (N : ℕ) (P : Measure X) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (trainingLaw N P) := by unfold trainingLaw; infer_instance

instance instTrainingFinite (N : ℕ) (P : Measure X) [IsFiniteMeasure P] :
    IsFiniteMeasure (trainingLaw N P) := by unfold trainingLaw; infer_instance

theorem trainingLaw_smul (N : ℕ) (P : Measure X) [IsFiniteMeasure P]
    {p : ℝ≥0∞} (hp : p ≠ ∞) : trainingLaw N (p • P) = p^N • trainingLaw N P := by
  let _ : IsFiniteMeasure (p • P) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hp.lt_top (measure_lt_top P _)⟩
  unfold trainingLaw
  apply Measure.pi_eq
  intro v _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

private theorem trainingLaw_succ (N : ℕ) (P : Measure X) [IsFiniteMeasure P] :
    (trainingLaw (N+1) P).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => X) 0) =
      P.prod (trainingLaw N P) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => P) 0).map_eq

theorem trainingLaw_mono (N : ℕ) {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : P ≤ Q) : trainingLaw N P ≤ trainingLaw N Q := by
  induction N with
  | zero =>
      have h0 : trainingLaw 0 P = trainingLaw 0 Q := by
        unfold trainingLaw
        apply Measure.pi_eq
        intro v _
        simp
      rw [h0]
  | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => X) 0
      have he : (e.symm ∘ e) = id := funext e.symm_apply_apply
      have hP : (P.prod (trainingLaw N P)).map e.symm = trainingLaw (N+1) P := by
        rw [← trainingLaw_succ N P, Measure.map_map e.symm.measurable e.measurable]
        rw [he,Measure.map_id]
      have hQ : (Q.prod (trainingLaw N Q)).map e.symm = trainingLaw (N+1) Q := by
        rw [← trainingLaw_succ N Q, Measure.map_map e.symm.measurable e.measurable]
        rw [he,Measure.map_id]
      exact hP ▸ hQ ▸ Measure.map_mono (Measure.prod_mono h ih) e.symm.measurable

/-- The projection of the true all-public latent branch is exactly
`p^N` times the independent public training law. Domination thereby handles
any loss measurable in the available data, not in the hidden labels. -/
theorem training_public_sublaw_le (N : ℕ) (base hidden : Measure X)
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden] {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    p^N • trainingLaw N base ≤ trainingLaw N (p • base + q • hidden) := by
  let _ : IsFiniteMeasure (p • base) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact hp.lt_top⟩
  let _ : IsFiniteMeasure (q • hidden) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact hq.lt_top⟩
  rw [← trainingLaw_smul N base hp]
  refine trainingLaw_mono N ?_
  intro E
  rw [Measure.add_apply]
  exact le_self_add

/-- Saved state includes every reused random value. `fresh (D,S)` is a
conditional law, not the marginal distribution averaged over training. -/
structure PreprocessingKernels (N : ℕ) (X S Z : Type*)
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z] where
  save : Kernel (Fin N → X) S
  fresh : Kernel ((Fin N → X) × S) Z
  save_probability : IsMarkovKernel save
  fresh_probability : IsMarkovKernel fresh
  offlineQueries : (Fin N → X) × S → ℝ≥0∞
  freshQueries : (Fin N → X) × S → ℝ≥0∞
  offlineQueries_measurable : Measurable offlineQueries
  freshQueries_measurable : Measurable freshQueries

/-- Evaluates any given nonnegative conditional loss on the joint data and
saved-state law; TV/Hellinger losses are plugged in before taking this expectation. -/
def conditionalRisk (N : ℕ) (P : Measure X) (A : PreprocessingKernels N X S Z)
    (loss : ((Fin N → X) × S) → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ds, loss ds ∂((trainingLaw N P).compProd A.save)

def freshQueryCost (N : ℕ) (P : Measure X) (A : PreprocessingKernels N X S Z) : ℝ≥0∞ :=
  conditionalRisk N P A A.freshQueries

def offlineQueryCost (N : ℕ) (P : Measure X) (A : PreprocessingKernels N X S Z) : ℝ≥0∞ :=
  conditionalRisk N P A A.offlineQueries

/-- Restrict the expected conditional risk to the exact all-background data
branch, even when the saved state depends arbitrarily on those data. -/
theorem all_background_expected_risk (N : ℕ) (base hidden : Measure X)
    [IsProbabilityMeasure base] [IsProbabilityMeasure hidden] {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hq : q ≠ ∞) (A : PreprocessingKernels N X S Z)
    (loss : ((Fin N → X) × S) → ℝ≥0∞) (hLoss : Measurable loss) :
    p^N * conditionalRisk N base A loss ≤ conditionalRisk N (p • base + q • hidden) A loss := by
  let _ : IsMarkovKernel A.save := A.save_probability
  let _ : IsFiniteMeasure (p • base + q • hidden) := ⟨by
    rw [Measure.add_apply, Measure.smul_apply,Measure.smul_apply]
    simpa only [smul_eq_mul,measure_univ,mul_one] using ENNReal.add_lt_top.mpr ⟨hp.lt_top,hq.lt_top⟩⟩
  unfold conditionalRisk
  rw [Measure.lintegral_compProd hLoss, Measure.lintegral_compProd hLoss]
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' (training_public_sublaw_le N base hidden hp hq) le_rfl

end
end DiffusionLower.Revision20261203
