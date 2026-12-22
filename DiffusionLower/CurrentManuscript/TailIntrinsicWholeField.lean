import DiffusionLower.CurrentManuscript.TailIntrinsicNecessity
import DiffusionLower.CurrentManuscript.TailWholeField

/-! The capped logarithmic obstruction applies to arbitrary full-field maps on the intrinsic class. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace DiffusionLower.CurrentManuscript

theorem necessary_intrinsic_field_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k) (he : 0 ≤ esc)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeIntrinsicSpatialClass d k δ esc 258,
      SqrtDiffusion.squaredHellinger I.target (F I.field : Measure (Euc d)) ≤ ε^2) :
    esc ≤ Real.sqrt 327680*ε/Real.sqrt (min k (Real.log ((d:ℝ)/(δ*ε)))) := by
  have hb := necessary_intrinsic_hellinger hd hδ hδ' hk hε hεsmall _ (fun _ hI => hI)
    (pairHellingerGuarantee_of_field_function F _ hF)
  have hε' : ε ≤ 1/10 := by
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith [currentTailSmallWeight_le_one]
  exact accuracy_sqrt_bound he hε.le (by norm_num) (lt_min (by linarith)
    (physical_accuracy_log_pos hd hδ hδ' hε hε').2) hb

theorem necessary_intrinsic_field_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k) (he : 0 ≤ esc)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeIntrinsicSpatialClass d k δ esc 258,
      SqrtDiffusion.totalVariationDistance I.target (F I.field : Measure (Euc d)) ≤ ε) :
    esc ≤ Real.sqrt (20480/currentTailSmallWeight)*ε/
      Real.sqrt (min k (Real.log (Real.exp 1*(d:ℝ)/δ))) := by
  have hb := necessary_intrinsic_tv hd hδ hδ' hk hε hεsmall _ (fun _ hI => hI)
    (pairTVGuarantee_of_field_function F _ hF)
  have hε' : ε ≤ 1/10 := by
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith [currentTailSmallWeight_le_one]
  exact accuracy_sqrt_bound he hε.le (by positivity [currentTailSmallWeight_pos]) (lt_min (by linarith)
    (physical_accuracy_log_pos hd hδ hδ' hε hε').1) hb

theorem necessary_intrinsic_algorithm_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hAcc : positiveSquaredHellingerOn A μ S ≤ ε^2) :
    esc^2*min k (Real.log ((d:ℝ)/(δ*ε))) ≤ 327680*ε^2 :=
  necessary_intrinsic_hellinger hd hδ hδ' hk hε hεsmall S hClass
    (pairHellingerGuarantee_of_algorithm A μ S hAcc)

theorem necessary_intrinsic_algorithm_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d k δ esc)) (hClass : allTimeIntrinsicSpatialClass d k δ esc 258 ⊆ S)
    (hAcc : positiveTVOn A μ S ≤ ε) :
    esc^2*min k (Real.log (Real.exp 1*(d:ℝ)/δ)) ≤ (20480/currentTailSmallWeight)*ε^2 :=
  necessary_intrinsic_tv hd hδ hδ' hk hε hεsmall S hClass
    (pairTVGuarantee_of_algorithm A μ S hAcc)

end DiffusionLower.CurrentManuscript
