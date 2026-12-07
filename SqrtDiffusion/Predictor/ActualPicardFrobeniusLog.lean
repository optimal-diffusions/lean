import SqrtDiffusion.Predictor.ActualPicardFrobenius
import SqrtDiffusion.Predictor.PicardFrobeniusMargin

noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Predictor
open Algorithm.Execution

theorem finePicardPerturbation_hasFDerivAt_frobenius_quarter_log_simple
    {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ} (hN : 0 < N)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Lop LF : ℝ}
    (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directFineNode (by omega : 2 ≤ N + 1) s h) p)
        (directFinePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode (by omega : 2 ≤ N + 1) s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directFineNode (by omega : 2 ≤ N + 1) s h) p)
          (directFinePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode (by omega : 2 ≤ N + 1) s h) p))))
        ≤ LF)
    (hκ : lebesgueLog N * h * Lop ≤ 1 / 4)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h))
    (hmargin : lebesgueLog N * h * LF * (3 + 8 / 3 * h * Lop + 4 * (lebesgueLog N * h * Lop)) ≤ 1 / 2) :
    HasFDerivAt (finePicardPerturbation prior (by omega : 2 ≤ N + 1) s h k u)
      (finePicardPerturbationDeriv prior (by omega : 2 ≤ N + 1) s h k u z) z ∧ Posterior.clmFrobeniusSq (finePicardPerturbationDeriv prior (by omega : 2 ≤ N + 1) s h k u z) ≤ 1 / 4 := by
  exact finePicardPerturbation_hasFDerivAt_frobenius_quarter (by omega) prior hprior s h z K hh
    (lebesgueLog_nonneg N) (lebesgueLog_nonneg N) hLop hLF
    (directFine_operator_bound_log hN s hh)
    (directFine_frobenius_bound_log hN s hh)
    hCertCovStartOp hCertCovStartF hCertCovNodesOp hCertCovNodesF
    (by linarith) k hk u hu
    (picard_frobenius_margin_of_simple hh.le hh2 (lebesgueLog_nonneg N) hLop
      (lebesgueLog_nonneg N) hLF hκ hmargin)

theorem coarsePicardPerturbation_hasFDerivAt_frobenius_quarter_log_simple
    {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ} (hN : 0 < N)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Lop LF : ℝ}
    (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directCoarseNode (by omega : 2 ≤ N + 1) s h) p)
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode (by omega : 2 ≤ N + 1) s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directCoarseNode (by omega : 2 ≤ N + 1) s h) p)
          (directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode (by omega : 2 ≤ N + 1) s h) p))))
        ≤ LF)
    (hκ : lebesgueLog N * h * Lop ≤ 1 / 4)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h))
    (hmargin : lebesgueLog N * h * LF * (3 + 8 / 3 * h * Lop + 4 * (lebesgueLog N * h * Lop)) ≤ 1 / 2) :
    HasFDerivAt (coarsePicardPerturbation prior (by omega : 2 ≤ N + 1) s h k u)
      (coarsePicardPerturbationDeriv prior (by omega : 2 ≤ N + 1) s h k u z) z ∧ Posterior.clmFrobeniusSq (coarsePicardPerturbationDeriv prior (by omega : 2 ≤ N + 1) s h k u z) ≤ 1 / 4 := by
  exact coarsePicardPerturbation_hasFDerivAt_frobenius_quarter (by omega) prior hprior s h z K hh
    (lebesgueLog_nonneg N) (lebesgueLog_nonneg N) hLop hLF
    (directCoarse_operator_bound_log hN s hh)
    (directCoarse_frobenius_bound_log hN s hh)
    hCertCovStartOp hCertCovStartF hCertCovNodesOp hCertCovNodesF
    (by linarith) k hk u hu
    (picard_frobenius_margin_of_simple hh.le hh2 (lebesgueLog_nonneg N) hLop
      (lebesgueLog_nonneg N) hLF hκ hmargin)

end SqrtDiffusion.Predictor
