import SqrtDiffusion.Posterior.TiltConditioningPrecisionData

/-! # Conditioned linearization with the full source anchor radius -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private theorem gaussianMatrixLinearMap_sub_apply (A B : ι → ι → ℝ) (g : EuclideanSpace ℝ ι) :
    gaussianMatrixLinearMap (fun i j => A i j - B i j) g =
      gaussianMatrixLinearMap A g - gaussianMatrixLinearMap B g := by
  ext i
  simp only [PiLp.sub_apply, gaussianMatrixLinearMap_apply]
  change ⟪WithLp.toLp 2 (A i) - WithLp.toLp 2 (B i), g⟫ = _
  rw [inner_sub_left]

section Linear
variable (a p c K R : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hβ : ‖β‖ ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * R ^ 2 ≤ 1 / 16)
include ha hp hc hK1 hR hU hβ hexp hK hE hcenter hsmall

/-- Linearization at the actual conditional covariance preserves the full-radius anchor.
The actual conditioning mean remains explicit. -/
theorem tiltConditioning_centered_linear_precision :
    MemLp (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
      tiltConditioningMean μ r U R - Real.sqrt a • gaussianMatrixLinearMap
        (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
          (tiltConditioningCenteredSignal μ r U R)) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
        tiltConditioningMean μ r U R - Real.sqrt a • gaussianMatrixLinearMap
          (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
            (tiltConditioningCenteredSignal μ r U R)) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (72 * a * p * R *
          (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
            (14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) := by
  let η := (14 * K / c) * Real.exp (K - c * R ^ 2 / 2)
  let σ := Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  obtain ⟨hA, _, hb, _, hF, _, _⟩ := tiltConditioning_recentered_precision_data
    (0 : EuclideanSpace ℝ ι) r U hU c K R (σ + η) hc hK1 hR
    (by simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]; positivity)
    hexp hK hE (by dsimp [η]; linarith) hcenter (by dsimp [σ]; linarith)
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hm := norm_tiltConditioningMean_le_radius r U hU R hA
  have hβs : ‖β - tiltConditioningMean μ r U R‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith)
  have h := gaussianTiltMean_bounded_linear_error_precision a p ha hp
    (β - tiltConditioningMean μ r U R) (tiltConditioningCenteredSignal μ r U R)
    (measurable_tiltConditioningCenteredSignal r U hU R) (2 * R) (by positivity) hβs
    (hb.mono fun _ h => h.1) (integral_tiltConditioningCenteredSignal r U hU R hA) (by nlinarith)
  have hrec (g : EuclideanSpace ℝ ι) := gaussianTiltMean_tiltConditioning_recenter
    (Real.sqrt a) β g r U hU R hR hA
  simp only [Real.sq_sqrt ha.le] at hrec
  have heq : (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
      tiltConditioningMean μ r U R - Real.sqrt a • gaussianMatrixLinearMap
        (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
          (tiltConditioningCenteredSignal μ r U R)) g) =
      fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a)
        (β - tiltConditioningMean μ r U R) (tiltConditioningCenteredSignal μ r U R) g -
        Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
          (tiltConditioningCenteredSignal μ r U R)) g := by
    funext g
    rw [hrec, add_sub_cancel_left]
  rw [heq]
  refine ⟨h.1, h.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hFscaled := mul_le_mul_of_nonneg_left hF (show 0 ≤ 72 * a * p * R by positivity)
  nlinarith
omit ha hβ hsmall in
/-- The actual covariance change has a genuine dimension-free Gaussian Lp correction. -/
theorem tiltConditioning_covariance_gaussian_error_precision :
    MemLp (fun g => Real.sqrt a • gaussianMatrixLinearMap
      (fun i j => secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
        (tiltConditioningCenteredSignal μ r U R) i j - secondMomentMatrix (μ := μ) U i j) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => Real.sqrt a • gaussianMatrixLinearMap
        (fun i j => secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
          (tiltConditioningCenteredSignal μ r U R) i j - secondMomentMatrix (μ := μ) U i j) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.sqrt a * Real.sqrt (p - 1) *
          ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) := by
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hF := (tiltConditioning_covariance_trace_error_le r U hU c K R hc hK1 hR hexp hK hcut hcenter).1
  rw [← secondMoment_tiltConditioningCenteredSignal_eq r U hU R] at hF
  have h := gaussianMatrixLinearMap_memLp_bound p hp
    (fun i j => secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
      (tiltConditioningCenteredSignal μ r U R) i j - secondMomentMatrix (μ := μ) U i j)
  refine ⟨h.1.const_smul (Real.sqrt a), ?_⟩
  change eLpNorm (Real.sqrt a • _) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt a) *
        ENNReal.ofReal (Real.sqrt (p - 1) * ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) := by
      gcongr
      exact h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)))
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1; ring

/-- Restricted linearization relative to the original covariance includes both recentering corrections. -/
theorem tiltConditioning_linear_precision :
    MemLp (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
        Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (72 * a * p * R *
          (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
            (14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) +
          ‖tiltConditioningMean μ r U R‖ + Real.sqrt a * Real.sqrt (p - 1) *
            ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) := by
  let S := secondMomentMatrix (μ := μ) U
  let SA := secondMomentMatrix (μ := tiltConditioningLaw μ r U R) (tiltConditioningCenteredSignal μ r U R)
  let m := tiltConditioningMean μ r U R
  let F := fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
    m - Real.sqrt a • gaussianMatrixLinearMap SA g
  let G := fun g => Real.sqrt a • gaussianMatrixLinearMap (fun i j => SA i j - S i j) g
  have hf := tiltConditioning_centered_linear_precision a p c K R ha hp hc hK1 hR β r U hU hβ
    hexp hK hE hcenter hsmall
  have hg := tiltConditioning_covariance_gaussian_error_precision a p c K R hp hc hK1 hR
    r U hU hexp hK hE hcenter
  have heq : (fun g => gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap S g) = fun g => (F g + m) + G g := by
    funext g
    dsimp [F, G]
    rw [gaussianMatrixLinearMap_sub_apply]
    module
  change MemLp _ _ _ ∧ eLpNorm (fun g => _ - Real.sqrt a • gaussianMatrixLinearMap S g) _ _ ≤ _
  rw [heq]
  refine ⟨(hf.1.add (memLp_const _)).add hg.1, ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  calc
    _ ≤ (eLpNorm F (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (fun _ : EuclideanSpace ℝ ι => m) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))) +
        eLpNorm G (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
    _ ≤ (ENNReal.ofReal (72 * a * p * R * (Real.sqrt (frobeniusSq S) +
        (14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) + ENNReal.ofReal ‖m‖) +
        ENNReal.ofReal (Real.sqrt a * Real.sqrt (p - 1) * ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) := by
      apply add_le_add (add_le_add hf.2 ?_) hg.2
      rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm]
      exact le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
end Linear

end SqrtDiffusion.Posterior
