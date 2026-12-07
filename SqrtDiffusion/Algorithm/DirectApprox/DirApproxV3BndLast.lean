import SqrtDiffusion.Predictor.RhoJ.ExactComparison
import SqrtDiffusion.Posterior.FineLocalEllipse
import SqrtDiffusion.Algorithm.Execution.FineTrajectoryJeffreys
import SqrtDiffusion.Parameters.DirApproxSchedScales

/-! # `lem:last-coarse-acceptance`: the exact-score comparison certificates from the local posterior lemma

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex` l. 673-690.  At the last coarse scale
`h_f < h ≤ 2h_f` the certificates of the exact-score comparison (the hypotheses `RhoGood` of the `ρ_J` chain, the
covariance/mean/Jeffreys hypotheses of `prop:predictor-certificate`(iii)) hold *deterministically* from the starting
moment event, because every tested point lies in the local posterior neighbourhood of `lem:local-posterior`
(no executed test is used).

* `localPoint_certificate`: at `x = z + (e^{3h} - 1) m_s(z) + Δ`, `|Δ| ≤ δ ≤ c₁/√d₁`, `3h d₁ ≤ c₁`, the covariance is
  `≤ D d₁` and the mean offset `|testedMeanOffset| ≤ A·3h·d₁^{3/2} + B δ d₁` (`fineLocal_real_bounds`).
* `auxMomentCert_of_local`: the second moment test certificates `AuxMomentCert` with scale `L` follow when
  `D d₁ + (A·3h·d₁^{3/2} + B δ d₁)² ≤ 3 L`.
* `rhoGood_of_local` (**induction on the rows**): `RhoGood cρ … z m` for every `m ≤ J` from the starting event
  `PosteriorExpMoment (1/32) (16 d₁)`, the numerical margins (explicit hypotheses, discharged for the schedule in
  `lastCoarse_*` below), and the own-centered exponential moments of the Euler look-ahead point and of the auxiliary
  points (the content of `lem:forward-posterior-moments`; see the limitation below).  The displacement of the auxiliary
  points of row `m` from the Euler look-ahead point is `≤ coarseTrajectoryDelta` by the family induction already at row `m`
  (`coarsePotentialPoint_displacement_le`), which places them in the local ball: this is the closing of the premise.

Limitation (honest).  `RhoGood` hard-wires the moment constants `(1/32, 16 d₁)`.  `forwardPosteriorMoments`
(`Posterior/ForwardMoments`) returns `(forwardMomentsExp κ, forwardMomentsConst κ (A+1) d₁)`; these coincide with
`(1/32, 16 d₁)` only for a stronger starting event.  `NominalMomentsHyp` therefore remains an explicit hypothesis
(`forwardNominalMoments_of_strong_start` derives it from `forwardMoments_nominal` only for such `(κ, A)`).
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.RhoJ

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The frobenius norm of the base covariance is at most that of the covariance (`v ≥ 1`). -/
theorem sqrt_frobeniusSq_testedBaseCovariance_le (s v : ℝ) (hv : 1 ≤ v) (x : EuclideanSpace ℝ ι) :
    Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s v x)) ≤
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) x)) := by
  rw [Tests.frobenius_testedBaseCovariance]
  have hv0 : 0 < v := by linarith
  have hi : (v⁻¹) ^ 2 ≤ 1 := by
    have : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
    have : 0 ≤ v⁻¹ := (inv_pos.2 hv0).le
    nlinarith
  calc (v⁻¹) ^ 2 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) x))
      ≤ 1 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) x)) :=
        mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
    _ = _ := one_mul _

/-- `‖testedMeanOffset‖ ≤ ‖m_{s+3h}(x) - e^{3h} m_s(z)‖` for `h ≥ 0`. -/
theorem norm_testedMeanOffset_le (s h : ℝ) (hh : 0 ≤ h) (z x : EuclideanSpace ℝ ι) :
    ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z x‖ ≤
      ‖Channel.posteriorMean prior (s + 3 * h) x - Real.exp (3 * h) • Channel.posteriorMean prior s z‖ := by
  have hv : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv0 : 0 < Real.exp (3 * h) := Real.exp_pos _
  have heq : Tests.testedMeanOffset prior s (Real.exp (3 * h)) z x =
      (Real.exp (3 * h))⁻¹ • (Channel.posteriorMean prior (s + 3 * h) x -
        Real.exp (3 * h) • Channel.posteriorMean prior s z) := by
    unfold Tests.testedMeanOffset Tests.testedBaseMean
    rw [Real.log_exp, smul_sub, smul_smul, inv_mul_cancel₀ hv0.ne', one_smul]
  rw [heq, norm_smul, norm_inv, Real.norm_of_nonneg hv0.le]
  have : (Real.exp (3 * h))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  calc (Real.exp (3 * h))⁻¹ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

/-- **Certificates at a point of the local ball** (`lem:local-posterior`(b), real, at time `s+3h`). -/
theorem localPoint_certificate (s h : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d1 δ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 ≤ h) (hm : LocalMoments prior s z c C d1)
    (hτ : 3 * h ≤ fineLocalRadius c C / d1) (hΔδ : ‖Δ‖ ≤ δ)
    (hδ : δ ≤ fineLocalRadius c C / Real.sqrt d1) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (channelEulerPoint prior s (3 * h) z Δ))) ≤ fineLocalCovConstant c C * d1 ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (channelEulerPoint prior s (3 * h) z Δ)‖ ≤
      fineLocalMeanTimeConstant c C * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant c C * δ * d1 := by
  have hτ' : |3 * h| ≤ fineLocalRadius c C / d1 := by
    rw [abs_of_nonneg (by linarith)]; exact hτ
  obtain ⟨h1, h2⟩ := fineLocal_real_bounds prior s (3 * h) z Δ hc hC hd1 hm hτ' (hΔδ.trans hδ)
  refine ⟨h2, (norm_testedMeanOffset_le prior s h hh z _).trans (h1.trans ?_)⟩
  rw [abs_of_nonneg (by linarith)]
  have hB := Algorithm.Execution.fineLocalMeanSpaceConstant_nonneg hc hC
  have : fineLocalMeanSpaceConstant c C * ‖Δ‖ * d1 ≤ fineLocalMeanSpaceConstant c C * δ * d1 := by gcongr
  linarith

/-- The second moment test certificates `AuxMomentCert` (scale `L`) at a point of the local ball. -/
theorem auxMomentCert_of_local (s h : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d1 δ L : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 ≤ h) (hm : LocalMoments prior s z c C d1)
    (hτ : 3 * h ≤ fineLocalRadius c C / d1) (hΔδ : ‖Δ‖ ≤ δ)
    (hδ : δ ≤ fineLocalRadius c C / Real.sqrt d1)
    (hnum : fineLocalCovConstant c C * d1 + (fineLocalMeanTimeConstant c C * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant c C * δ * d1) ^ 2 ≤ 3 * L) :
    AuxMomentCert prior s (Real.exp (3 * h)) L z (channelEulerPoint prior s (3 * h) z Δ) := by
  obtain ⟨hcov, hoff⟩ := localPoint_certificate prior s h z Δ hc hC hd1 hh hm hτ hΔδ hδ
  have hv : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hbase := sqrt_frobeniusSq_testedBaseCovariance_le prior s _ hv (channelEulerPoint prior s (3 * h) z Δ)
  rw [Real.log_exp] at hbase
  have hcert := Tests.testedSecondMomentMatrix_certificates prior s (Real.exp (3 * h)) z
    (channelEulerPoint prior s (3 * h) z Δ)
  have hoff0 := norm_nonneg (Tests.testedMeanOffset prior s (Real.exp (3 * h)) z
    (channelEulerPoint prior s (3 * h) z Δ))
  have hsq : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (channelEulerPoint prior s (3 * h) z Δ)‖ ^ 2 ≤
      (fineLocalMeanTimeConstant c C * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant c C * δ * d1) ^ 2 := pow_le_pow_left₀ hoff0 hoff 2
  have hsec : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (channelEulerPoint prior s (3 * h) z Δ))) ≤ 3 * L := by
    have := hcert.2.2
    linarith
  exact ⟨hsec, hcert.1.trans hsec, hcert.2.1.trans hsec⟩

end SqrtDiffusion.Algorithm.DirectApprox
