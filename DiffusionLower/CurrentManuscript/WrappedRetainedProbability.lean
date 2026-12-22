import DiffusionLower.CurrentManuscript.WrappedCompactProbability
import DiffusionLower.CurrentManuscript.WrappedLocalGood
import DiffusionLower.Revision20261203.PreprocessingWrappedLocalEvents

/-! Conditioning the current periodic local event costs only the actual retention factor two. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 1600000

theorem currentWrappedPayloadBad_measurable {m n : ℕ} {ell v t ρ : ℝ}
    (hl : 0<ell) (hv : 0<v) (ht : 0<t) (hn : 0<n) (x : Euc m) :
    MeasurableSet (currentWrappedPayloadBad (n:=n) ell v t ρ x) := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let Z := fun U : Fin n → Fin m → ℝ => empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  have hZ := wrapped_empirical_measurable_at hl hv hn (0:Euc m)
  have hData := wrapped_empirical_measurable_at hl (wrappedBridgeVariance_pos hv ht) hn p
  have hD : Measurable (fun U : Fin n → Fin m → ℝ =>
      wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x) := hData.div hZ
  have hG : Measurable (fun U : Fin n → Fin m → ℝ => weightedAverage W G n U) := by
    unfold weightedAverage
    exact (Finset.measurable_sum _ (fun i _ =>
      ((wrappedWordReal_measurable ell s p).comp (measurable_pi_apply i)).smul
      ((wrappedLogGradient_measurable ell s p).comp (measurable_pi_apply i)))).const_smul ((n:ℝ)⁻¹)
  have hEq (U : Fin n → Fin m → ℝ) :
      ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ =
        (v/(v+t))/Z U*‖weightedAverage W G n U‖ :=
    wrapped_ratio_phaseDerivative_norm_exact hl hv ht hn U x (wrapped_empirical_real_pos hl hv hn _ U)
  unfold currentWrappedPayloadBad
  simp_rw [hEq]
  exact ((measurableSet_le hD measurable_const).inter
    (measurableSet_le ((measurable_const.div hZ).mul hG.norm) measurable_const)).compl

theorem current_wrapped_retained_probability {m n : ℕ} {ell v t ρ : ℝ}
    (hl : 0<ell) (hv : 0<v) (ht : 0<t) (hρ : 0≤ρ) (hn : 0<n) (x : Euc m)
    (E : Set (Fin n → Fin m → ℝ)) (hE : MeasurableSet E)
    (hRet : ∀U∈E,|empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1|≤1/4)
    (hMass : (1/2:ℝ≥0∞) ≤ iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n E) :
    let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let s := Real.toNNReal (wrappedBridgeVariance v t)
    let p := wrappedBridgeCenter v t x
    let W := wrappedWordReal ell s p
    let g := wrappedLogGradient ell s p
    (retainedBookLaw (iidLaw μ n) E).real (currentWrappedPayloadBad ell v t ρ x)≤
      2*(iidLaw μ n).real {U | 2<likelihoodAverage W n U ∨ ρ/2<‖weightedAverage W g n U‖} := by
  intro μ s p W g
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  apply wrapped_retained_real_charges_subset (iidLaw μ n) hE hMass
  intro U hU
  by_contra hNot
  have hNot' : ¬(2<likelihoodAverage W n U ∨ ρ/2<‖weightedAverage W g n U‖) := hNot
  push Not at hNot'
  exact current_wrapped_normalized_good hl hv ht hρ hn U x (hRet U hU.2) hNot'.1 hNot'.2 hU.1

end DiffusionLower.CurrentManuscript
