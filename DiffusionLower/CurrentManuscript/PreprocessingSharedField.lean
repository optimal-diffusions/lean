import DiffusionLower.CurrentManuscript.TailSeparation
import DiffusionLower.CurrentManuscript.TailPairedPair
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional
import SqrtDiffusion.Probability.HellingerDistance

/-! Actual conditional losses remain incompatible when a common-field pair has matching clean batches. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem shared_field_batch_hellinger_incompatible
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (P Q : Input d d δ esc) (hsame : P.field=Q.field)
    (C D : Measure (Euc d)) [IsProbabilityMeasure C] [IsProbabilityMeasure D]
    {p q α Δ : ℝ} (hp : 0≤p) (hpq : p≤q) (hq : q≤1) (hN : (N:ℝ)*(q-p)≤1/2)
    (hP : P.prior=commonTrainingMixture C D p) (hQ : Q.prior=commonTrainingMixture C D q)
    (hα : 0≤α) (hSep : 4*α<Δ)
    (hTargets : Δ≤Real.sqrt (squaredHellinger P.target Q.target))
    (hAccP : (∫ x, ambientConditionalLoss true A F fresh P x ∂originalTrainingLaw kind δ P.prior offline)≤α)
    (hAccQ : (∫ x, ambientConditionalLoss true A F fresh Q x ∂originalTrainingLaw kind δ Q.prior offline)≤α) : False := by
  let u := ambientConditionalLoss true A F fresh P
  let v := ambientConditionalLoss true A F fresh Q
  have hNonneg (I : Input d d δ esc) (x : PairData d N × Ω) :
      0≤ambientConditionalLoss true A F fresh I x := Real.sqrt_nonneg _
  have hMatch (x : PairData d N × Ω) : Δ≤u x+v x := by
    let K := ambientConditionalOutputKernel A F fresh P.field P.field_ok.1
    let L := ambientConditionalOutputKernel A F fresh Q.field Q.field_ok.1
    let _ : IsMarkovKernel K := ambientConditionalOutputKernel_markov A F fresh P.field P.field_ok.1
    let _ : IsMarkovKernel L := ambientConditionalOutputKernel_markov A F fresh Q.field Q.field_ok.1
    have hEq : (L x : Measure (Euc d))=K x := by
      change ambientConditionalOutput A F fresh Q.field x=ambientConditionalOutput A F fresh P.field x
      rw [hsame]
    have hh := sqrt_squaredHellinger_triangle P.target (K x) Q.target
    rw [squaredHellinger_comm (K x) Q.target] at hh
    have hV : v x=Real.sqrt (squaredHellinger Q.target (K x)) := by
      change Real.sqrt (squaredHellinger Q.target (L x))=_
      simp only [hEq]
    change Δ≤Real.sqrt (squaredHellinger P.target (K x))+v x
    rw [hV]
    exact hTargets.trans hh
  let C' := diffusionObservation kind δ C
  let D' := diffusionObservation kind δ D
  have hPe : originalTrainingLaw (N:=N) kind δ P.prior offline=
      (Measure.pi (fun _ : Fin N => commonTrainingMixture C' D' p)).prod offline := by
    unfold originalTrainingLaw
    rw [hP,commonTrainingMixture_observe]
    rfl
  have hQe : originalTrainingLaw (N:=N) kind δ Q.prior offline=
      (Measure.pi (fun _ : Fin N => commonTrainingMixture C' D' q)).prod offline := by
    unfold originalTrainingLaw
    rw [hQ,commonTrainingMixture_observe]
    rfl
  have hu := ambientConditionalLoss_integrable true A F fresh P (originalTrainingLaw kind δ P.prior offline)
  have hv := ambientConditionalLoss_integrable true A F fresh Q (originalTrainingLaw kind δ Q.prior offline)
  rw [hPe] at hu hAccP
  rw [hQe] at hv hAccQ
  exact commonSeededTraining_expected_conditional_risk_incompatible
    (fun _ : Fin N => C') (fun _ : Fin N => D') hp hpq hq hN offline u v
    (hNonneg P) (hNonneg Q) hα hSep (fun D ω => hMatch (D,ω)) hu hv hAccP hAccQ

theorem currentTailPrior_common_training_mixture {d : ℕ} (hd : 1≤d) (δ R β w : ℝ) :
    currentTailPrior hd δ R β w=commonTrainingMixture
      ((tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)).map (tailLine hd))
      ((tailReciprocalLaw (Real.sqrt δ/4) R).map (tailLine hd)) (w*β) := by
  rw [currentTailPrior_eq_map]
  change (commonTrainingMixture _ _ (w*β)).map (tailLine hd)=_
  exact map_commonTrainingMixture _ _ _ _ (tailLine hd).continuous.measurable

end DiffusionLower.CurrentManuscript
