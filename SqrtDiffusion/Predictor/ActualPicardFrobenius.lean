import SqrtDiffusion.Predictor.PicardFrobenius
import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation

noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Predictor
open Algorithm.Execution

theorem finePicardPerturbation_hasFDerivAt_frobenius_bound
    {d : Type*} [Fintype d] [DecidableEq d] {J : ℕ} (hJ : 2 ≤ J)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 < h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hUop : ∀ (A : Fin J →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp (directFineCoeff hJ s h) A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : Fin J →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp (directFineCoeff hJ s h) A u))
            ≤ ΛF * B * (u - s))
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directFineNode hJ s h) p)
        (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode hJ s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directFineNode hJ s h) p)
          (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode hJ s h) p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h)) :
    HasFDerivAt (finePicardPerturbation prior hJ s h k u)
      (finePicardPerturbationDeriv prior hJ s h k u z) z ∧
    Real.sqrt (Posterior.clmFrobeniusSq
      (picardJacobian (directFineNode hJ s h) (directFineCoeff hJ s h) s z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u -
        (1 + (Real.exp (u - s) - 1) • (Channel.posteriorCovariance prior) s z))) ≤
      ΛF * (u - s) * LF *
        (1 +
          ((Real.exp h - 1) * Lop +
            Λop * h * Lop * (1 + Real.exp h)) /
              (1 - Λop * h * Lop) +
          Real.exp h) := by
  refine ⟨hasFDerivAt_finePicardPerturbation prior hJ s h hprior k u z, ?_⟩
  exact hs_picardJacobian_sub_euler_le (directFineNode hJ s h) (directFineCoeff hJ s h) s h z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) K hh.le hΛop hΛF hLop hLF (directFineNode_mem hJ s hh) hUop hUF hCertCovStartOp hCertCovStartF
    (fun r hr p => by simpa only [directFinePicard_eq_nodalPicard_linOp] using hCertCovNodesOp r hr p)
    (fun r hr p => by simpa only [directFinePicard_eq_nodalPicard_linOp] using hCertCovNodesF r hr p)
    hκ k hk u hu

theorem finePicardPerturbation_hasFDerivAt_frobenius_quarter
    {d : Type*} [Fintype d] [DecidableEq d] {J : ℕ} (hJ : 2 ≤ J)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 < h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hUop : ∀ (A : Fin J →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp (directFineCoeff hJ s h) A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : Fin J →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp (directFineCoeff hJ s h) A u))
            ≤ ΛF * B * (u - s))
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directFineNode hJ s h) p)
        (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode hJ s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directFineNode hJ s h) p)
          (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directFineNode hJ s h) p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h))
    (hmargin : ΛF * h * LF * (1 + ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) / (1 - Λop * h * Lop) + Real.exp h) ≤ 1 / 2) :
    HasFDerivAt (finePicardPerturbation prior hJ s h k u)
      (finePicardPerturbationDeriv prior hJ s h k u z) z ∧ Posterior.clmFrobeniusSq (finePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4 := by
  refine ⟨hasFDerivAt_finePicardPerturbation prior hJ s h hprior k u z, ?_⟩
  exact clmFrobeniusSq_picardJacobian_sub_euler_le_quarter (directFineNode hJ s h) (directFineCoeff hJ s h) s h z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) K hh.le hΛop hΛF hLop hLF (directFineNode_mem hJ s hh) hUop hUF hCertCovStartOp hCertCovStartF
    (fun r hr p => by simpa only [directFinePicard_eq_nodalPicard_linOp] using hCertCovNodesOp r hr p)
    (fun r hr p => by simpa only [directFinePicard_eq_nodalPicard_linOp] using hCertCovNodesF r hr p)
    hκ k hk u hu hmargin

theorem coarsePicardPerturbation_hasFDerivAt_frobenius_bound
    {d : Type*} [Fintype d] [DecidableEq d] {J : ℕ} (hJ : 2 ≤ J)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 < h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hUop : ∀ (A : (Fin J × Fin J) →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp (directCoarseCoeff hJ s h) A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : (Fin J × Fin J) →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp (directCoarseCoeff hJ s h) A u))
            ≤ ΛF * B * (u - s))
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directCoarseNode hJ s h) p)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode hJ s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directCoarseNode hJ s h) p)
          (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode hJ s h) p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h)) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h k u)
      (coarsePicardPerturbationDeriv prior hJ s h k u z) z ∧
    Real.sqrt (Posterior.clmFrobeniusSq
      (picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u -
        (1 + (Real.exp (u - s) - 1) • (Channel.posteriorCovariance prior) s z))) ≤
      ΛF * (u - s) * LF *
        (1 +
          ((Real.exp h - 1) * Lop +
            Λop * h * Lop * (1 + Real.exp h)) /
              (1 - Λop * h * Lop) +
          Real.exp h) := by
  refine ⟨hasFDerivAt_coarsePicardPerturbation prior hJ s h hprior k u z, ?_⟩
  exact hs_picardJacobian_sub_euler_le (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s h z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) K hh.le hΛop hΛF hLop hLF (directCoarseNode_mem hJ s hh) hUop hUF hCertCovStartOp hCertCovStartF
    (fun r hr p => by simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hCertCovNodesOp r hr p)
    (fun r hr p => by simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hCertCovNodesF r hr p)
    hκ k hk u hu

theorem coarsePicardPerturbation_hasFDerivAt_frobenius_quarter
    {d : Type*} [Fintype d] [DecidableEq d] {J : ℕ} (hJ : 2 ≤ J)
    (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s h : ℝ) (z : EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 < h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hUop : ∀ (A : (Fin J × Fin J) →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp (directCoarseCoeff hJ s h) A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : (Fin J × Fin J) →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp (directCoarseCoeff hJ s h) A u))
            ≤ ΛF * B * (u - s))
    (hCertCovStartOp : ‖(Channel.posteriorCovariance prior) s z‖ ≤ Lop)
    (hCertCovStartF : Real.sqrt (Posterior.clmFrobeniusSq ((Channel.posteriorCovariance prior) s z)) ≤ LF)
    (hCertCovNodesOp : ∀ r < K, ∀ p,
      ‖(Channel.posteriorCovariance prior) ((directCoarseNode hJ s h) p)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode hJ s h) p))‖
        ≤ Lop)
    (hCertCovNodesF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        ((Channel.posteriorCovariance prior) ((directCoarseNode hJ s h) p)
          (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) r ((directCoarseNode hJ s h) p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h))
    (hmargin : ΛF * h * LF * (1 + ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) / (1 - Λop * h * Lop) + Real.exp h) ≤ 1 / 2) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h k u)
      (coarsePicardPerturbationDeriv prior hJ s h k u z) z ∧ Posterior.clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h k u z) ≤ 1 / 4 := by
  refine ⟨hasFDerivAt_coarsePicardPerturbation prior hJ s h hprior k u z, ?_⟩
  exact clmFrobeniusSq_picardJacobian_sub_euler_le_quarter (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s h z (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) K hh.le hΛop hΛF hLop hLF (directCoarseNode_mem hJ s hh) hUop hUF hCertCovStartOp hCertCovStartF
    (fun r hr p => by simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hCertCovNodesOp r hr p)
    (fun r hr p => by simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hCertCovNodesF r hr p)
    hκ k hk u hu hmargin

end SqrtDiffusion.Predictor
