import SqrtDiffusion.Algorithm.Execution.CoarseJointSoundness
import SqrtDiffusion.Posterior.EulerDensity

/-! # Certificates from the actual accepted, jointly accurate moment observation

This exports the existing tested-matrix certificates at their actual scale. The
covariance CLM is not identified here with a derivative of a nominal point map. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped Classical
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s v eps L : ℝ) (z x : EuclideanSpace ℝ ι)

theorem channelCovariance_eq_scale_testedBase (hv : 0 < v) :
    Posterior.channelCovarianceMatrix prior (s + Real.log v) x =
      v^2 • Tests.testedBaseCovariance prior s v x := by
  ext i j
  change _ = v^2 * ((v⁻¹)^2 * _)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hv), one_pow, one_mul]

theorem channelCovariance_frobenius_eq_scale_testedBase (hv : 0 < v) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) =
      v^2 * Real.sqrt (Posterior.frobeniusSq (Tests.testedBaseCovariance prior s v x)) := by
  rw [Tests.frobenius_testedBaseCovariance, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (ne_of_gt hv), one_pow, one_mul]

/-- The full matrix, scaled covariance, mean offset, and stored trace error. -/
def MomentCertificates (r : Tests.ExactMomentRun (ι := ι) J) : Prop :=
  Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) ≤ 3*L ∧
  Real.sqrt (Posterior.frobeniusSq (Tests.testedBaseCovariance prior s v x)) ≤ 3*L ∧
  ‖Tests.testedMeanOffset prior s v z x‖^2 ≤ 3*L ∧
  |r.traceEstimate - Matrix.trace (Tests.testedSecondMomentMatrix prior s v z x)| ≤ 12*L+eps/200

theorem momentCertificates_of_accepted_jointGood (r : Tests.ExactMomentRun (ι := ι) J)
    (heps : 0 < eps) (hepsL : eps ≤ L)
    (hgood : ¬ObservedMomentJointBad prior z (momentObservation s v eps x r))
    (haccept : r.momentStatistic ≤ L) : MomentCertificates prior s v eps L z x r := by
  obtain ⟨hlo, _, htrace⟩ := observedMoment_joint_accuracy prior z _ hgood
  change Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) / 2 - eps/200 ≤ r.momentStatistic at hlo
  change |r.traceEstimate - Matrix.trace (Tests.testedSecondMomentMatrix prior s v z x)| ≤
    4 * Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) + eps/200 at htrace
  have hF : Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s v z x)) ≤ 3*L := by linarith
  have hc := Tests.testedSecondMomentMatrix_certificates prior s v z x
  exact ⟨hF, hc.1.trans hF, hc.2.1.trans hF, by linarith⟩

theorem momentCertificates_covariance (r : Tests.ExactMomentRun (ι := ι) J) (hv : 0 < v)
    (hc : MomentCertificates prior s v eps L z x r) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) ≤ 3*v^2*L := by
  rw [channelCovariance_frobenius_eq_scale_testedBase prior s v x hv]
  nlinarith [mul_le_mul_of_nonneg_left hc.2.1 (sq_nonneg v)]

theorem momentCertificates_covariance_source (r : Tests.ExactMomentRun (ι := ι) J)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hc : MomentCertificates prior s v eps L z x r) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) ≤ 12*L := by
  have h := Tests.channelCovariance_frobenius_le_four_testedSecondMoment prior s v hvlo hvhi z x
  exact h.trans (by linarith [hc.1])

theorem momentCertificates_covariance_clm (r : Tests.ExactMomentRun (ι := ι) J)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hc : MomentCertificates prior s v eps L z x r) :
    Posterior.clmFrobeniusSq (Channel.posteriorCovariance prior (s+Real.log v) x) ≤ 144*L^2 := by
  have h := momentCertificates_covariance_source prior s v eps L z x r hvlo hvhi hc
  have h0 := Real.sqrt_nonneg (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x))
  have hsq := Real.sq_sqrt (show 0 ≤ Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x) by
    unfold Posterior.frobeniusSq; positivity)
  rw [Posterior.clmFrobeniusSq_posteriorCovariance]
  change Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x) ≤ _
  nlinarith

theorem momentCertificates_failure_jointBad (r : Tests.ExactMomentRun (ι := ι) J)
    (heps : 0 < eps) (hepsL : eps ≤ L) (haccept : r.momentStatistic ≤ L)
    (hfail : ¬MomentCertificates prior s v eps L z x r) :
    ObservedMomentJointBad prior z (momentObservation s v eps x r) := by
  by_contra hg
  exact hfail (momentCertificates_of_accepted_jointGood prior s v eps L z x r heps hepsL hg haccept)

end SqrtDiffusion.Algorithm.Execution
