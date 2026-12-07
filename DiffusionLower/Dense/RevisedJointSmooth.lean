import DiffusionLower.Dense.RevisedLossTime
import DiffusionLower.SquareRoot.RevisedSmooth

/-!
# Joint smoothness of the actual revised dense oracle

The true current loss is smooth in time, while the pin-matched reference
kernel and finite sums are smooth jointly in time and space.
-/

open MeasureTheory
open scoped ContDiff BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize cloudSize_pos omega cutoff contDiff_cutoff)

variable {d M : ℕ}

section Reduction

variable (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M) (beta K E : ℝ)

include hd

theorem contDiffAt_likelihoodWeight (ij : WordIndex M) {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => likelihoodWeight C p.1 p.2 ij) q := by
  have hsize : ((cloudSize M ij.1 : ℝ)) ≠ 0 := by
    exact_mod_cast (cloudSize_pos M ij.1).ne'
  exact (contDiffAt_gaussianKernel_sub hq (C ij : Euc d)).div
    (contDiffAt_const.mul (SquareRoot.Revised.contDiffAt_referenceDensity (show 1 ≤ d from hd) hq))
    (mul_ne_zero hsize (referenceDensity_pos hd hq q.2).ne')

theorem contDiffAt_likelihoodRatio {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => likelihoodRatio C beta p.1 p.2) q := by
  classical
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun ij _ => contDiffAt_likelihoodWeight hd C ij hq))

theorem contDiffAt_posteriorResidual (ij : WordIndex M) {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => posteriorResidual C p.1 p.2 ij) q :=
  contDiffAt_const.sub (SquareRoot.Revised.contDiffAt_referenceMean (show 1 ≤ d from hd) hq)

theorem contDiffAt_fullNumerator {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => fullNumerator C p.1 p.2) q := by
  classical
  exact ContDiffAt.sum fun ij _ =>
    (contDiffAt_likelihoodWeight hd C ij hq).smul
      (contDiffAt_posteriorResidual hd C ij hq)

theorem contDiffAt_removedNumerator {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => removedNumerator C K p.1 p.2) q := by
  classical
  refine ContDiffAt.sum fun ij _ => ?_
  have hw := contDiffAt_likelihoodWeight hd C ij hq
  have hcut : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => cutoff (likelihoodWeight C p.1 p.2 ij / K)) q :=
    contDiff_cutoff.contDiffAt.comp q (hw.div_const K)
  exact (hw.mul (contDiffAt_const.sub hcut)).smul
    (contDiffAt_posteriorResidual hd C ij hq)

include hM

/-- The exact score of the dense prior is jointly smooth. -/
theorem contDiffAt_exactScore_prior {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => exactScore (prior C beta) p.1 p.2) q := by
  have hratio := contDiffAt_likelihoodRatio hd C beta hq
  have hrat0 : likelihoodRatio C beta q.1 q.2 ≠ 0 := by
    have := half_le_likelihoodRatio hd C hbeta hbeta' hq q.2
    linarith
  have hreference : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => exactScore (Cloud.Revised.reference d) p.1 p.2) q := by
    refine ((contDiffAt_fst.inv hq.ne').smul
      ((SquareRoot.Revised.contDiffAt_referenceMean (show 1 ≤ d from hd) hq).sub contDiffAt_snd)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
    have hp' : (0 : ℝ) < p.1 := hp
    let _ := Cloud.Revised.isProbabilityMeasure_reference hd
    rw [PhysicalChannel.exactScore_eq _ (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) hp']
    rfl
  have hcorrection : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => (omega M beta / (p.1 * likelihoodRatio C beta p.1 p.2)) •
        fullNumerator C p.1 p.2) q :=
    (contDiffAt_const.div (contDiffAt_fst.mul hratio)
      (mul_ne_zero hq.ne' hrat0)).smul (contDiffAt_fullNumerator hd C hq)
  refine (hreference.add hcorrection).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  exact exactScore_prior hd hM C hbeta hbeta' hp' p.2

/-- **M7 for `lem:dense-oracle`.**  The dense oracle is jointly `C^∞` at
positive noise variances. -/
theorem contDiffOn_oracle {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc d => oracle C beta K E q.1 q.2) (positiveTime d) := by
  have hloss : ∀ {t : ℝ}, 0 < t → ContDiffAt ℝ ∞ (loss C beta K) t := fun {t} ht =>
    contDiffAt_loss (K := K) hd C hbeta hbeta' ht
  intro q hq
  have hq' : (0 : ℝ) < q.1 := hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hratio := contDiffAt_likelihoodRatio hd C beta hq'
  have hrat0 : likelihoodRatio C beta q.1 q.2 ≠ 0 := by
    have := half_le_likelihoodRatio hd C hbeta hbeta' hq' q.2
    linarith
  have hgate : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => gate C beta K E p.1) q := by
    have hcomp : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => loss C beta K p.1) q :=
      (hloss hq').comp q contDiffAt_fst
    exact contDiffAt_const.sub
      (contDiff_cutoff.contDiffAt.comp q ((contDiffAt_const.mul hcomp).div_const E))
  have hmain : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => exactScore (prior C beta) p.1 p.2 -
        (gate C beta K E p.1 * omega M beta /
          (p.1 * likelihoodRatio C beta p.1 p.2)) • removedNumerator C K p.1 p.2) q :=
    (contDiffAt_exactScore_prior hd hM C hbeta hbeta' hq').sub
      (((hgate.mul contDiffAt_const).div (contDiffAt_fst.mul hratio)
        (mul_ne_zero hq'.ne' hrat0)).smul
          (contDiffAt_removedNumerator hd C K hq'))
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq'] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [oracle, ite_eq_left hp']

end Reduction

end
end DiffusionLower.Dense.Revised
