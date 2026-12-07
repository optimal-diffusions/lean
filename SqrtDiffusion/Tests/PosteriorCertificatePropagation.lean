import SqrtDiffusion.Tests.PosteriorMomentMatrix
import SqrtDiffusion.Tests.EqualTimeJeffreys

/-! # Actual equal-time and starting-posterior KL propagation

These bounds consume already available mean certificates. The displacement
bound for a newly constructed auxiliary point remains a preceding-iterate T4
obligation, not a conclusion or an assumed independence statement here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem toReal_jeffreys_equalTime_offsets (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : v ≠ 0) (z x Δ : E) :
    (jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal =
      v * ⟪Δ, testedMeanOffset prior s v z (x+Δ) - testedMeanOffset prior s v z x⟫ := by
  rw [toReal_jeffreys_equalTime]
  have he : Channel.posteriorMean prior (s+Real.log v) (x+Δ) - Channel.posteriorMean prior (s+Real.log v) x =
      v • (testedMeanOffset prior s v z (x+Δ) - testedMeanOffset prior s v z x) := by
    unfold testedMeanOffset testedBaseMean
    simp only [sub_sub_sub_cancel_right, smul_sub, smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hdiff : x - (x+Δ) = -Δ := by abel
  rw [hdiff, show Channel.posteriorMean prior (s+Real.log v) x -
    Channel.posteriorMean prior (s+Real.log v) (x+Δ) =
      -(Channel.posteriorMean prior (s+Real.log v) (x+Δ) -
        Channel.posteriorMean prior (s+Real.log v) x) by abel, he]
  simp only [inner_neg_neg, inner_smul_right]

theorem norm_le_sqrt_three_mul_of_sq_le {ζ : E} {L : ℝ} (_hL : 0 ≤ L) (hζ : ‖ζ‖^2 ≤ 3*L) :
    ‖ζ‖ ≤ Real.sqrt 3 * Real.sqrt L := by
  have h := Real.sqrt_le_sqrt hζ
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num)] at h
  exact h

theorem equalTime_jeffreys_le_of_mean_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v L : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : E)
    (hE : ‖testedMeanOffset prior s v z x‖^2 ≤ 3*L)
    (hAux : ‖testedMeanOffset prior s v z (x+Δ)‖^2 ≤ 3*L) :
    (jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal ≤
      4 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt L := by
  have hv : 0 < v := by linarith
  rw [toReal_jeffreys_equalTime_offsets prior s v hv.ne' z x Δ]
  have hnorm := norm_sub_le (testedMeanOffset prior s v z (x+Δ)) (testedMeanOffset prior s v z x)
  have hEnorm := norm_le_sqrt_three_mul_of_sq_le hL hE
  have hAuxnorm := norm_le_sqrt_three_mul_of_sq_le hL hAux
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm Δ
    (testedMeanOffset prior s v z (x+Δ) - testedMeanOffset prior s v z x))
  have hstep := mul_le_mul_of_nonneg_left hinner hv.le
  have hsize : ‖testedMeanOffset prior s v z (x+Δ) - testedMeanOffset prior s v z x‖ ≤
      2 * (Real.sqrt 3 * Real.sqrt L) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsize (norm_nonneg Δ)
  have hscaled := mul_le_mul_of_nonneg_left hprod hv.le
  have hvprod := mul_le_mul_of_nonneg_right hvhi (show 0 ≤ ‖Δ‖ * (2*(Real.sqrt 3*Real.sqrt L)) by positivity)
  nlinarith only [hstep, hscaled, hvprod]

/-- The genuine three-point exponential-family identity with the source sign. -/
theorem toReal_klDiv_start_auxiliary (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z x Δ : E) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal =
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x)).toReal +
      (klDiv (Channel.posterior prior (s+Real.log v) x)
        (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal +
      v * ⟪Δ, testedMeanOffset prior s v z x⟫ := by
  have hsame := Posterior.toReal_klDiv_posterior_spatial_threepoint prior
    (s+Real.log v) (s+Real.log v) x x Δ
  simp only [sub_self, Real.exp_zero, one_smul, inner_zero_right,
    klDiv_self, ENNReal.toReal_zero, zero_add] at hsame
  rw [Posterior.toReal_klDiv_posterior_spatial_threepoint, ← hsame]
  rw [show s+Real.log v-s = Real.log v by ring, Real.exp_log hv]
  have he : v • Channel.posteriorMean prior s z - Channel.posteriorMean prior (s+Real.log v) x =
      -(v • testedMeanOffset prior s v z x) := by
    unfold testedMeanOffset testedBaseMean
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    abel
  rw [he, inner_neg_right, inner_smul_right]
  ring

theorem starting_kl_le_of_jeffreys_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v L j0 j1 : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : E)
    (hE : ‖testedMeanOffset prior s v z x‖^2 ≤ 3*L)
    (hJ0 : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x) ≤ ENNReal.ofReal j0)
    (hJ1 : jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log v) (x+Δ)) ≤ ENNReal.ofReal j1)
    (hj0 : 0 ≤ j0) (hj1 : 0 ≤ j1) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal ≤
      j0+j1+2*Real.sqrt 3*‖Δ‖*Real.sqrt L := by
  have hv : 0 < v := by linarith
  rw [toReal_klDiv_start_auxiliary prior s v hv]
  have hKL0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((klDiv_le_jeffreysDiv _ _).trans hJ0)
  have hKL1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((klDiv_le_jeffreysDiv _ _).trans hJ1)
  rw [ENNReal.toReal_ofReal hj0] at hKL0
  rw [ENNReal.toReal_ofReal hj1] at hKL1
  have hnorm := norm_le_sqrt_three_mul_of_sq_le hL hE
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm Δ (testedMeanOffset prior s v z x))
  have hscaled := mul_le_mul_of_nonneg_left hi hv.le
  have hsize := mul_le_mul_of_nonneg_left hnorm (norm_nonneg Δ)
  have hprod := mul_le_mul_of_nonneg_left hsize hv.le
  have hcap := mul_le_mul_of_nonneg_right hvhi (show 0 ≤ ‖Δ‖*(Real.sqrt 3*Real.sqrt L) by positivity)
  nlinarith only [hKL0, hKL1, hscaled, hprod, hcap]

/-- The actual moment certificates supply both mean bounds used in propagation. -/
theorem equalTime_jeffreys_le_of_secondMoment_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v L : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : E)
    (hE : Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) ≤ 3*L)
    (hAux : Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z (x+Δ))) ≤ 3*L) :
    (jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal ≤
      4 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt L :=
  equalTime_jeffreys_le_of_mean_certificates prior s v L hvlo hvhi hL z x Δ
    ((testedSecondMomentMatrix_certificates prior s v z x).2.1.trans hE)
    ((testedSecondMomentMatrix_certificates prior s v z (x+Δ)).2.1.trans hAux)

theorem starting_kl_le_of_secondMoment_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v L j0 j1 : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : E)
    (hE : Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z x)) ≤ 3*L)
    (hJ0 : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) x) ≤ ENNReal.ofReal j0)
    (hJ1 : jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log v) (x+Δ)) ≤ ENNReal.ofReal j1)
    (hj0 : 0 ≤ j0) (hj1 : 0 ≤ j1) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) (x+Δ))).toReal ≤
      j0+j1+2*Real.sqrt 3*‖Δ‖*Real.sqrt L :=
  starting_kl_le_of_jeffreys_certificates prior s v L j0 j1 hvlo hvhi hL z x Δ
    ((testedSecondMomentMatrix_certificates prior s v z x).2.1.trans hE) hJ0 hJ1 hj0 hj1

end SqrtDiffusion.Tests
