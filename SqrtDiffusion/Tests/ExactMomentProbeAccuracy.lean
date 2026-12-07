import SqrtDiffusion.Tests.ExactMomentRun
import SqrtDiffusion.Tests.PosteriorMomentMatrix
import SqrtDiffusion.Tests.GaussianProbeJoint

/-! # Actual exact moment probes from deterministic posterior finite differences -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

abbrev exactMomentTestRun (μ : Measure E) [IsProbabilityMeasure μ] (s v : ℝ)
    (z x : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) : ExactMomentRun (ι := ι) N :=
  runExactMoment (Channel.posteriorMean μ) (s + Real.log v) v x (Channel.posteriorMean μ s z) δ N gs

/-- Every realized common-step probe has the source deterministic vector and scalar error. -/
theorem exactMomentTestRun_probe_accuracy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (s v : ℝ) (hv : 1 ≤ v) (z x : E) (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (N : ℕ) (gs : Fin N → E) (i : Fin N) :
    ‖(exactMomentTestRun μ s v z x δ N gs).probes i -
      Posterior.gaussianMatrixLinearMap (testedSecondMomentMatrix μ s v z x) (gs i)‖ ≤
        δ / (200 * (1 + ‖gs i‖)) ∧
    |⟪gs i, (exactMomentTestRun μ s v z x δ N gs).probes i -
      Posterior.gaussianMatrixLinearMap (testedSecondMomentMatrix μ s v z x) (gs i)⟫| ≤ δ / 200 := by
  let ε := exactProbeCommonStep (s + Real.log v) x δ N gs
  have he : 0 < ε := exactProbeCommonStep_pos _ x δ hδ N gs
  have ha := exactPosteriorFiniteDifference_accuracy μ hμ hm (s + Real.log v) x (gs i) δ ε hδ hδone he
    (exactProbeCommonStep_le _ x δ hδ N gs i)
  have hvpos : 0 < v := by linarith
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hvpos).mpr hv
  have hinv0 : 0 ≤ v⁻¹ := (inv_pos.mpr hvpos).le
  have hscale : (v⁻¹) ^ 2 ≤ 1 := by nlinarith
  have heq : (exactMomentTestRun μ s v z x δ N gs).probes i -
      Posterior.gaussianMatrixLinearMap (testedSecondMomentMatrix μ s v z x) (gs i) =
      (v⁻¹) ^ 2 • (exactPosteriorFiniteDifference μ (s + Real.log v) x (gs i) ε -
        Channel.posteriorCovariance μ (s + Real.log v) x (gs i)) := by
    rw [testedSecondMomentMatrix_apply]
    dsimp [exactMomentTestRun, runExactMoment, runExactMomentCached, testedMeanOffset,
      testedBaseMean, exactPosteriorFiniteDifference, ε]
    module
  constructor
  · rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := mul_le_mul_of_nonneg_left ha.1 (sq_nonneg v⁻¹)
    exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (show 0 ≤ δ / (200 * (1 + ‖gs i‖)) by positivity))
  · rw [heq, inner_smul_right, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hh := mul_le_mul_of_nonneg_left ha.2 (sq_nonneg v⁻¹)
    exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (show 0 ≤ δ / 200 by positivity))

/-- Actual RMS and trace perturbations follow pointwise on the complete realized array. -/
theorem exactMomentTestRun_statistics_accuracy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (s v : ℝ) (hv : 1 ≤ v) (z x : E) (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (N : ℕ) (hN : 0 < N) (gs : Fin N → E) :
    |(exactMomentTestRun μ s v z x δ N gs).momentStatistic -
      Real.sqrt (gaussianProbeMomentSq (testedSecondMomentMatrix μ s v z x) N gs)| ≤ δ / 200 ∧
    |(exactMomentTestRun μ s v z x δ N gs).traceEstimate -
      gaussianArrayQuadratic (testedSecondMomentMatrix μ s v z x) N gs| ≤ δ / 200 := by
  let A := testedSecondMomentMatrix μ s v z x
  let f : Fin N → (Fin N → E) → E := fun i gs => (exactMomentTestRun μ s v z x δ N gs).probes i
  let ideal : Fin N → (Fin N → E) → E := fun i gs => Posterior.gaussianMatrixLinearMap A (gs i)
  have hnode (i : Fin N) : ‖f i gs - ideal i gs‖ ≤ δ / 200 := by
    have hh := (exactMomentTestRun_probe_accuracy μ hμ hm s v hv z x δ hδ hδone N gs i).1
    apply hh.trans
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith [norm_nonneg (gs i)])
  have hRMS := rootMeanSquare_le_of_node_bounds N hN (fun i gs => f i gs - ideal i gs) gs (δ / 200) (by positivity) hnode
  have hRMSrev := rootMeanSquare_le_of_node_bounds N hN (fun i gs => ideal i gs - f i gs) gs (δ / 200) (by positivity)
    (fun i => by rw [norm_sub_rev]; exact hnode i)
  have hfi := rootMeanSquare_le_add_difference N f ideal gs
  have hif := rootMeanSquare_le_add_difference N ideal f gs
  constructor
  · change |rootMeanSquare N f gs - rootMeanSquare N ideal gs| ≤ δ / 200
    apply abs_sub_le_iff.mpr
    constructor <;> linarith
  · let D : Fin N → ℝ := fun i => ⟪gs i, f i gs - ideal i gs⟫
    have heq : (exactMomentTestRun μ s v z x δ N gs).traceEstimate - gaussianArrayQuadratic A N gs =
        (N : ℝ)⁻¹ * ∑ i, D i := by
      change (N : ℝ)⁻¹ * (∑ i, ⟪gs i, f i gs⟫) - (N : ℝ)⁻¹ * (∑ i, ⟪gs i, ideal i gs⟫) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [D, inner_sub_right]
    rw [heq, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
    have hDs : (∑ i, |D i|) ≤ ∑ _ : Fin N, δ / 200 := by
      apply Finset.sum_le_sum
      intro i _
      exact (exactMomentTestRun_probe_accuracy μ hμ hm s v hv z x δ hδ hδone N gs i).2
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ i, |D i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, δ / 200 := mul_le_mul_of_nonneg_left hDs (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

end SqrtDiffusion.Tests
