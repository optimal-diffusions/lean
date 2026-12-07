import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryCoefficients
import SqrtDiffusion.Parameters.CoarseTrajectoryFieldBudget

/-! # Actual canonical Picard rows inherit the derived trajectory certificate -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- The array that represents P_k: proof-only zero coefficients at k=0, then the old sampled array. -/
def coarsePriorCoefficient : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι
  | 0 => fun _ _ => 0
  | k+1 => coarsePicardCoefficient prior hJ s h z k

theorem canonicalCoarsePicard_eq_prior_hull (hh : 0 < h) (k : ℕ) (q : Fin J) {t : ℝ}
    (ht : t ∈ directCoarsePanel J s h q) :
    canonicalCoarsePicard prior hJ s h k t z =
      coarseHullCurve prior J s h z (coarsePriorCoefficient prior hJ s h z k) q t := by
  cases k with
  | zero => exact canonicalCoarsePicard_zero_eq_hull prior hJ s h z q t
  | succ k => exact canonicalCoarsePicard_succ_eq_hull prior hJ s h z hh k q ht

theorem coarsePicardCoefficient_eq_hull_samples (hh : 0 < h) (k : ℕ) (q r : Fin J) :
    coarsePicardCoefficient prior hJ s h z k q r = coarseCoefficient hJ
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (coarseHullCurve prior J s h z (coarsePriorCoefficient prior hJ s h z k) q)) q r := by
  unfold coarsePicardCoefficient coarseCoefficient
  congr 1
  funext j
  unfold directCoarseSamples directCenteredField
  dsimp only
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q
    (lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh q)).le
      (Fin.cast (by omega) j))]

variable (Cstar b d1 L : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (26/25) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

/-- The complex field of the actual kth Picard curve is analytic with the source-sized bound. -/
theorem canonicalCoarsePicard_analytic (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) (coarseTrajectoryFieldBound J b L)
      (coarseHullField prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  obtain ⟨U, hU, hd, hsub, hbound⟩ := analyticOnBernsteinEllipse_coarseHullField prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q (by omega) p.step_pos h3 hC hT
    p.tilt_guard p.epsilon_sq_guard
  exact ⟨U,hU,hd,hsub,fun u hu => (hbound u hu).trans p.field_bound⟩

/-- Every actual old-array coefficient, including the endpoint modes, has the source bound. -/
theorem coarsePicardCoefficient_bound (q r : Fin J) :
    (26/25:ℝ)^r.val * ‖coarsePicardCoefficient prior hJ s h z k q r‖ ≤
      54*coarseTrajectoryFieldBound J b L := by
  rw [coarsePicardCoefficient_eq_hull_samples prior hJ s h z p.step_pos k q r]
  exact (coarseCoefficient_hull_bound prior hJ s h z Cstar
    (coarsePriorCoefficient prior hJ s h z k) p.step_pos h3 hC hT
    p.tilt_guard p.epsilon_sq_guard q r).trans
      (mul_le_mul_of_nonneg_left p.field_bound (by norm_num))

/-- The pointwise covariance statement concerns the actual posterior on the whole real panel. -/
theorem canonicalCoarsePicard_covariance (q : Fin J) {t : ℝ}
    (ht : t ∈ directCoarsePanel J s h q) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior hJ s h k t z))) ≤ 7584*L := by
  have he : (t:ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)) (by norm_num) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q he
  have hbound := coarseHullCovariance_norm_le prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q (by omega) p.step_pos h3 hC hT p.tilt_guard he
  have hreal : coarseHullCovariance prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z k) q (t:ℂ) = fun i j =>
      (channelCovarianceMatrix prior t (canonicalCoarsePicard prior hJ s h k t z) i j : ℂ) := by
    funext i j
    rw [coarseHullCovariance_real prior J s h z (coarsePriorCoefficient prior hJ s h z k) q Cstar
      (by omega) p.step_pos (by linarith) t hς,
      ← canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos k q ht]
  rw [hreal, ← sqrt_frobeniusSq_eq_complexFrobeniusNorm] at hbound
  exact hbound.trans_eq (by ring)
end SqrtDiffusion.Algorithm.Execution
