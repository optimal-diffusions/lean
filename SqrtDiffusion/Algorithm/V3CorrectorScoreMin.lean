import SqrtDiffusion.Algorithm.V3CorrectorExactScore

/-!
# The physical score error integral against the integral of the score error

Radial clipping is non-expansive and bounded, so the clipped difference of two drifts is at most
`min{(1+η)|m̂ - m|, 2R}` (`norm_correctorClip_sub_le`, `norm_correctorClip_sub_le_two_mul`).  Hence the physical score
error `physicalScoreError` is at most the integral of `min{(1+η)²|m̂_{s+u}(Z_u) - m_{s+u}(Z_u)|², (2R)²}`, the
form of `prop:corrector` ("The score error") up to the constants.
-/

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v}

theorem physicalScoreError_le_min (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
    (hh : 0 ≤ h) (heta : 0 < eta) (hR : 0 ≤ R)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score))
    (ℓ : H) (Zp : VectorPath 0 h ι) :
    physicalScoreError hJ s h eta R z m stored hh (exactVarianceScore prior) score ℓ Zp ≤
      ∫ u in (0 : ℝ)..h, min ((1 + eta) ^ 2 * ‖Oracle.normalizedField score (s + u) (Zp (projIcc 0 h hh u)) -
        Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u))‖ ^ 2) ((2 * R) ^ 2) := by
  have hZ : Measurable (fun u : ℝ => Zp (projIcc 0 h hh u)) :=
    Zp.continuous.measurable.comp continuous_projIcc.measurable
  have hm1 : Measurable (fun u : ℝ => Oracle.normalizedField score (s + u) (Zp (projIcc 0 h hh u))) :=
    (Oracle.measurable_normalizedField hscore).comp ((measurable_const.add measurable_id).prodMk hZ)
  have hm2 : Measurable (fun u : ℝ => Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u))) :=
    (Channel.measurable_posteriorMean prior).comp ((measurable_const.add measurable_id).prodMk hZ)
  have hM : Measurable (fun u : ℝ => correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)) :=
    measurable_correctorGuidingMean hJ s h eta measurable_const measurable_const measurable_const
      (measurable_id.const_add s)
  have hc1 : Measurable (fun u : ℝ => correctorClip R ((1 + eta) • (Oracle.normalizedField (exactVarianceScore prior)
      (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))) := by
    rw [normalizedField_exactVarianceScore]
    exact measurable_correctorClip measurable_const ((hm2.sub hM).const_smul (1 + eta))
  have hc2 : Measurable (fun u : ℝ => correctorClip R ((1 + eta) • (Oracle.normalizedField score
      (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))) :=
    measurable_correctorClip measurable_const ((hm1.sub hM).const_smul (1 + eta))
  have hi1 : IntervalIntegrable (fun u : ℝ => ‖correctorClip R ((1 + eta) • (Oracle.normalizedField
      (exactVarianceScore prior) (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))) -
      correctorClip R ((1 + eta) • (Oracle.normalizedField score
      (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))‖ ^ 2) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    refine Measure.integrableOn_of_bounded (M := (2 * R) ^ 2) (by simp) ((hc1.sub hc2).norm.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := (norm_sub_le _ _).trans (add_le_add (norm_correctorClip_le hR ((1 + eta) • (Oracle.normalizedField
      (exactVarianceScore prior) (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))))
      (norm_correctorClip_le hR ((1 + eta) • (Oracle.normalizedField score
      (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))))
    nlinarith [norm_nonneg (correctorClip R ((1 + eta) • (Oracle.normalizedField
      (exactVarianceScore prior) (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))) -
      correctorClip R ((1 + eta) • (Oracle.normalizedField score
      (s + u) (Zp (projIcc 0 h hh u)) - correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))))]
  have hi2 : IntervalIntegrable (fun u : ℝ => min ((1 + eta) ^ 2 * ‖Oracle.normalizedField score (s + u)
      (Zp (projIcc 0 h hh u)) - Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u))‖ ^ 2) ((2 * R) ^ 2))
      volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    refine Measure.integrableOn_of_bounded (M := (2 * R) ^ 2) (by simp) ?_ ?_
    · exact (((hm1.sub hm2).norm.pow_const 2).const_mul _).min measurable_const |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_right _ _
  unfold physicalScoreError
  refine intervalIntegral.integral_mono_on hh hi1 hi2 (fun u _ => ?_)
  rw [normalizedField_exactVarianceScore]
  set a := (1 + eta) • (Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u)) -
    correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))
  set b := (1 + eta) • (Oracle.normalizedField score (s + u) (Zp (projIcc 0 h hh u)) -
    correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))
  have h1 : ‖correctorClip R a - correctorClip R b‖ ≤ (1 + eta) * ‖Oracle.normalizedField score (s + u)
      (Zp (projIcc 0 h hh u)) - Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u))‖ := by
    refine (norm_correctorClip_sub_le hR a b).trans (le_of_eq ?_)
    simp only [a, b]
    rw [← smul_sub, norm_smul_of_nonneg (by linarith : 0 ≤ 1 + eta), sub_sub_sub_cancel_right, norm_sub_rev]
  have h2 := norm_correctorClip_sub_le_two_mul hR a b
  refine le_min ?_ ?_
  · calc _ ≤ ((1 + eta) * ‖Oracle.normalizedField score (s + u)
          (Zp (projIcc 0 h hh u)) - Channel.posteriorMean prior (s + u) (Zp (projIcc 0 h hh u))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  · exact pow_le_pow_left₀ (norm_nonneg _) h2 2

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
