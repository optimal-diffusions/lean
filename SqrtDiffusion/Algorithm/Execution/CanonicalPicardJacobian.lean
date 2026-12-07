import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Predictor.PicardJacobian
import SqrtDiffusion.Channel.CovarianceDerivative
import SqrtDiffusion.Posterior.EulerDensity

/-! # Canonical Picard maps and their genuine starting-point derivatives

Every field derivative is the proved posterior covariance derivative. These
identities provide no numerical Frobenius bound or injectivity certificate. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ)

def canonicalFinePicard (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  directFinePicard hJ s h z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) k u

def canonicalCoarsePicard (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) k u

def canonicalFineJacobian (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  picardJacobian (directFineNode hJ s h) (directFineCoeff hJ s h) s z
    (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u

def canonicalCoarseJacobian (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z
    (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u

theorem hasFDerivAt_canonicalFinePicard (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (canonicalFinePicard prior hJ s h k u)
      (canonicalFineJacobian prior hJ s h k u z) z :=
  hasFDerivAt_directFinePicard hJ s h z _ _
    (Channel.hasFDerivAt_posteriorMean prior hp s z)
    (fun _ _ => Channel.hasFDerivAt_posteriorMean prior hp _ _) k u

theorem hasFDerivAt_canonicalCoarsePicard (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (canonicalCoarsePicard prior hJ s h k u)
      (canonicalCoarseJacobian prior hJ s h k u z) z :=
  hasFDerivAt_directCoarsePicard hJ s h z _ _
    (Channel.hasFDerivAt_posteriorMean prior hp s z)
    (fun _ _ => Channel.hasFDerivAt_posteriorMean prior hp _ _) k u

theorem continuous_canonicalFinePicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Continuous (canonicalFinePicard prior hJ s h k u) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_canonicalFinePicard prior hJ s h hp k u z).continuousAt

theorem continuous_canonicalCoarsePicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Continuous (canonicalCoarsePicard prior hJ s h k u) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k u z).continuousAt

theorem measurable_canonicalFinePicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (canonicalFinePicard prior hJ s h k u) :=
  (continuous_canonicalFinePicard prior hJ s h hp k u).measurable

theorem measurable_canonicalCoarsePicard (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (canonicalCoarsePicard prior hJ s h k u) :=
  (continuous_canonicalCoarsePicard prior hJ s h hp k u).measurable

theorem canonicalFinePicard_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalFinePicard prior hJ s h 0 u z = Posterior.eulerMap prior s (u-s) z := rfl

theorem canonicalCoarsePicard_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalCoarsePicard prior hJ s h 0 u z = Posterior.eulerMap prior s (u-s) z := rfl

theorem canonicalFineJacobian_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalFineJacobian prior hJ s h 0 u z = Posterior.eulerJacobian prior s (u-s) z := rfl

theorem canonicalCoarseJacobian_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalCoarseJacobian prior hJ s h 0 u z = Posterior.eulerJacobian prior s (u-s) z := rfl

theorem canonicalFineJacobian_succ (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalFineJacobian prior hJ s h (k+1) u z =
      Posterior.eulerJacobian prior s (u-s) z +
        linOp (directFineCoeff hJ s h) (fun j =>
          (Channel.posteriorCovariance prior (directFineNode hJ s h j)
            (canonicalFinePicard prior hJ s h k (directFineNode hJ s h j) z)).comp
            (canonicalFineJacobian prior hJ s h k (directFineNode hJ s h j) z) -
          Real.exp (directFineNode hJ s h j-s) • Channel.posteriorCovariance prior s z) u := by
  simp only [canonicalFineJacobian, picardJacobian, canonicalFinePicard,
    directFinePicard_eq_nodalPicard_linOp, Posterior.eulerJacobian]
  rfl

theorem canonicalCoarseJacobian_succ (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalCoarseJacobian prior hJ s h (k+1) u z =
      Posterior.eulerJacobian prior s (u-s) z +
        linOp (directCoarseCoeff hJ s h) (fun p =>
          (Channel.posteriorCovariance prior (directCoarseNode hJ s h p)
            (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h p) z)).comp
            (canonicalCoarseJacobian prior hJ s h k (directCoarseNode hJ s h p) z) -
          Real.exp (directCoarseNode hJ s h p-s) • Channel.posteriorCovariance prior s z) u := by
  simp only [canonicalCoarseJacobian, picardJacobian, canonicalCoarsePicard,
    directCoarsePicard_eq_nodalPicard_linOp, Posterior.eulerJacobian]
  rfl

end SqrtDiffusion.Algorithm.Execution
