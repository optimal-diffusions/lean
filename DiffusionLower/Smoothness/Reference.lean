import DiffusionLower.Smoothness.ParametricIntegral
import DiffusionLower.Smoothness.Kernel
import DiffusionLower.Dense.Oracle

/-!
# M7.6 for the reference cloud

The smoothed density and the posterior mean of `Cloud.reference m` are jointly
`C^∞` at positive noise variances.  Both are integrals of a jointly smooth
integrand against a probability measure carried by the compact public ball, so
`contDiffOn_integral_of_compact_carrier` applies.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ContDiff

namespace DiffusionLower

variable {m : ℕ}

/-- The reference cloud is carried by the public ball. -/
theorem reference_compl_publicBall (m : ℕ) :
    Cloud.reference m (Cloud.publicBall m)ᶜ = 0 := by
  rw [Cloud.reference, cond_apply (Cloud.measurableSet_publicBall m)]
  simp

/-- The Gaussian kernel, as a function of the pair `(t,x)` and the integration
variable, is jointly smooth at positive noise variances. -/
theorem contDiffOn_kernel_sub (m : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : (ℝ × Euc m) × Euc m => gaussianKernel m p.1.1 (p.1.2 - p.2))
      (positiveTime m ×ˢ (univ : Set (Euc m))) := by
  intro p hp
  have hp1 : (0 : ℝ) < p.1.1 := hp.1
  refine ContDiffAt.contDiffWithinAt ?_
  have hA : ContDiff ℝ ∞ (fun q : (ℝ × Euc m) × Euc m => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hB : ContDiff ℝ ∞ (fun q : (ℝ × Euc m) × Euc m => q.1.2 - q.2) :=
    (contDiff_snd.comp contDiff_fst).sub contDiff_snd
  have hmap : ContDiffAt ℝ ∞
      (fun q : (ℝ × Euc m) × Euc m => ((q.1.1, q.1.2 - q.2) : ℝ × Euc m)) p :=
    (hA.prodMk hB).contDiffAt
  have hcomp := (contDiffAt_gaussianKernel (q := (p.1.1, p.1.2 - p.2)) hp1).comp p hmap
  exact hcomp

/-- **The reference smoothed density is jointly `C^∞`.** -/
theorem contDiffOn_referenceDensity (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m => Dense.referenceDensity m p.1 p.2)
      (positiveTime m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hcompact : IsCompact (Cloud.publicBall m) := isCompact_closedBall _ _
  exact contDiffOn_integral_of_compact_carrier (isOpen_positiveTime m) hcompact
    (reference_compl_publicBall m)
    (fun a y => gaussianKernel m a.1 (a.2 - y)) (contDiffOn_kernel_sub m)

/-- The unnormalized first moment of the reference posterior is jointly `C^∞`. -/
theorem contDiffOn_referenceNumerator (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m =>
        ∫ y, gaussianKernel m p.1 (p.2 - y) • y ∂(Cloud.reference m))
      (positiveTime m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hcompact : IsCompact (Cloud.publicBall m) := isCompact_closedBall _ _
  refine contDiffOn_integral_of_compact_carrier (isOpen_positiveTime m) hcompact
    (reference_compl_publicBall m)
    (fun a y => gaussianKernel m a.1 (a.2 - y) • y) ?_
  exact (contDiffOn_kernel_sub m).smul (contDiff_snd.contDiffOn)

/-- **The reference posterior mean is jointly `C^∞`.** -/
theorem contDiffOn_referenceMean (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc m => Dense.referenceMean m p.1 p.2)
      (positiveTime m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hden := contDiffOn_referenceDensity hm
  have hnum := contDiffOn_referenceNumerator hm
  have hinv : ContDiffOn ℝ ∞
      (fun p : ℝ × Euc m => (Dense.referenceDensity m p.1 p.2)⁻¹) (positiveTime m) :=
    hden.inv fun p hp => (Dense.referenceDensity_pos hm hp p.2).ne'
  refine (hinv.smul hnum).congr fun p hp => ?_
  have hp' : (0 : ℝ) < p.1 := hp
  show Dense.referenceMean m p.1 p.2 = (Dense.referenceDensity m p.1 p.2)⁻¹ •
    ∫ y, gaussianKernel m p.1 (p.2 - y) • y ∂(Cloud.reference m)
  exact Dense.posteriorMean_eq_weighted_integral (Cloud.reference m)
    (Dense.memLp_id_reference hm) hp' p.2

/-! ### The forms the dense oracle asks for -/

theorem contDiffAt_referenceDensity (hm : 1 ≤ m) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => Dense.referenceDensity m p.1 p.2) q :=
  (contDiffOn_referenceDensity hm).contDiffAt ((isOpen_positiveTime m).mem_nhds hq)

theorem contDiffAt_referenceMean (hm : 1 ≤ m) {q : ℝ × Euc m} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => Dense.referenceMean m p.1 p.2) q :=
  (contDiffOn_referenceMean hm).contDiffAt ((isOpen_positiveTime m).mem_nhds hq)

end DiffusionLower
