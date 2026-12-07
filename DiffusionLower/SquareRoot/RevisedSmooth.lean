import DiffusionLower.SquareRoot.RevisedOracle
import DiffusionLower.Smoothness.Reference

/-! Joint smoothness of the actual revised normalized oracle on all t>0. -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff BigOperators
namespace DiffusionLower.SquareRoot.Revised
variable {m N : ℕ}

/-- **The reference smoothed density is jointly `C^∞`.** -/
theorem contDiffOn_referenceDensity (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m => referenceDensity m p.1 p.2)
      (positiveTime m) := by
  have := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hcompact : IsCompact (DiffusionLower.Cloud.Revised.publicBall m) := isCompact_closedBall _ _
  exact contDiffOn_integral_of_compact_carrier (isOpen_positiveTime m) hcompact
    (DiffusionLower.Cloud.Revised.reference_publicBall_compl m)
    (fun a y => gaussianKernel m a.1 (a.2 - y)) (contDiffOn_kernel_sub m)

/-- The unnormalized first moment of the reference posterior is jointly `C^∞`. -/
theorem contDiffOn_referenceNumerator (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m =>
        ∫ y, gaussianKernel m p.1 (p.2 - y) • y ∂(DiffusionLower.Cloud.Revised.reference m))
      (positiveTime m) := by
  have := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hcompact : IsCompact (DiffusionLower.Cloud.Revised.publicBall m) := isCompact_closedBall _ _
  refine contDiffOn_integral_of_compact_carrier (isOpen_positiveTime m) hcompact
    (DiffusionLower.Cloud.Revised.reference_publicBall_compl m)
    (fun a y => gaussianKernel m a.1 (a.2 - y) • y) ?_
  exact (contDiffOn_kernel_sub m).smul (contDiff_snd.contDiffOn)

/-- **The reference posterior mean is jointly `C^∞`.** -/
theorem contDiffOn_referenceMean (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m => referenceMean m p.1 p.2)
      (positiveTime m) := by
  have := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hden := contDiffOn_referenceDensity hm
  have hnum := contDiffOn_referenceNumerator hm
  have hinv : ContDiffOn ℝ ∞
      (fun p : ℝ × Euc m => (referenceDensity m p.1 p.2)⁻¹) (positiveTime m) :=
    hden.inv fun p hp => (DiffusionLower.Cloud.Revised.referenceDensity_pos hm hp p.2).ne'
  refine (hinv.smul hnum).congr fun p hp => ?_
  have hp' : (0 : ℝ) < p.1 := hp
  show referenceMean m p.1 p.2 = (referenceDensity m p.1 p.2)⁻¹ •
    ∫ y, gaussianKernel m p.1 (p.2 - y) • y ∂(DiffusionLower.Cloud.Revised.reference m)
  exact Dense.posteriorMean_eq_weighted_integral (DiffusionLower.Cloud.Revised.reference m)
    (DiffusionLower.Cloud.Revised.memLp_reference hm) hp' p.2

/-! ### The forms the dense oracle asks for -/

theorem contDiffAt_referenceDensity (hm : 1 ≤ m) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => referenceDensity m p.1 p.2) q :=
  (contDiffOn_referenceDensity hm).contDiffAt ((isOpen_positiveTime m).mem_nhds hq)

theorem contDiffAt_referenceMean (hm : 1 ≤ m) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => referenceMean m p.1 p.2) q :=
  (contDiffOn_referenceMean hm).contDiffAt ((isOpen_positiveTime m).mem_nhds hq)


theorem contDiffAt_referenceField (hm : 1 ≤ m) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => referenceField m p.1 p.2) q := by
  have h := (contDiffAt_fst.inv hq.ne').smul
    ((contDiffAt_referenceMean hm hq).sub contDiffAt_snd)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime m).mem_nhds hq] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [referenceField, ite_eq_left hp']
  rfl

/-! ### The empirical cloud -/

theorem contDiffAt_empiricalDensity (S : Cloud m N) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => smoothedDensity (empiricalPrior S) p.1 p.2) q := by
  classical
  have hsum : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m =>
      ∑ j : Fin N, (N : ℝ)⁻¹ * gaussianKernel m p.1 (p.2 - (S j : Euc m))) q :=
    ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul (contDiffAt_gaussianKernel_sub hq ((S j : Euc m)))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards with p using smoothedDensity_empiricalPrior S p.1 p.2

theorem contDiffAt_empiricalNumerator (S : Cloud m N) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => empiricalNumerator S p.1 p.2) q := by
  classical
  refine ContDiffAt.sum fun j _ => ?_
  have hk : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m =>
      gaussianKernel m p.1 (p.2 - (S j : Euc m)) • (S j : Euc m)) q :=
    (contDiffAt_gaussianKernel_sub hq ((S j : Euc m))).smul contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ × Euc m => ((N : ℝ)⁻¹)) q := contDiffAt_const
  exact hc.smul hk

theorem contDiffAt_empiricalMean (hN : 0 < N) (S : Cloud m N) {q : ℝ × Euc m}
    (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => empiricalMean S p.1 p.2) q :=
  ((contDiffAt_empiricalDensity S hq).inv (empiricalDensity_pos hN S hq q.2).ne').smul
    (contDiffAt_empiricalNumerator S hq)

theorem contDiffAt_likelihoodRatio (hm : 1 ≤ m) (S : Cloud m N) {q : ℝ × Euc m}
    (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => likelihoodRatio S p.1 p.2) q :=
  (contDiffAt_empiricalDensity S hq).div (contDiffAt_referenceDensity hm hq)
    (DiffusionLower.Cloud.Revised.referenceDensity_pos hm hq q.2).ne'

theorem contDiffAt_scoreDifference (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => scoreDifference S p.1 p.2) q :=
  (contDiffAt_fst.inv hq.ne').smul
    ((contDiffAt_empiricalMean hN S hq).sub (contDiffAt_referenceMean hm hq))

theorem contDiffAt_energy (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => energy S p.1 p.2) q := by
  have hnorm : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => ‖scoreDifference S p.1 p.2‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q (contDiffAt_scoreDifference hm hN S hq)
  exact (contDiffAt_fst.mul (contDiffAt_likelihoodRatio hm S hq)).mul hnorm

/-- **M7.7.**  The single-cloud oracle is jointly `C^∞` at positive noise
variances, with no further hypothesis. -/
theorem contDiffOn_oracle (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N) (esc : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => oracle S esc q.1 q.2) (positiveTime m) := by
  intro q hq
  have hq' : (0 : ℝ) < q.1 := hq
  refine ContDiffAt.contDiffWithinAt ?_
  have htime : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => timeMask p.1) q :=
    Dense.contDiff_cutoff.contDiffAt.comp q
      (contDiffAt_const.mul contDiffAt_fst)
  have hmask : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => Dense.cutoff (4 * energy S p.1 p.2 / esc ^ 2)) q :=
    Dense.contDiff_cutoff.contDiffAt.comp q
      ((contDiffAt_const.mul (contDiffAt_energy hm hN S hq')).div_const (esc ^ 2))
  have hF := contDiffAt_likelihoodRatio hm S hq'
  have hpos : 1 + likelihoodRatio S q.1 q.2 ≠ 0 := by
    have hh := likelihoodRatio_pos hm hN S hq' q.2
    positivity
  have hmc : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => mixtureCorrection S p.1 p.2) q :=
    (hF.div (contDiffAt_const.add hF) hpos).smul (contDiffAt_scoreDifference hm hN S hq')
  have hmain : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => referenceField m p.1 p.2 +
        (timeMask p.1 * Dense.cutoff (4 * energy S p.1 p.2 / esc ^ 2)) •
          mixtureCorrection S p.1 p.2) q :=
    (contDiffAt_referenceField hm hq').add ((htime.mul hmask).smul hmc)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime m).mem_nhds hq'] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [oracle, ite_eq_left hp']


end DiffusionLower.SquareRoot.Revised
