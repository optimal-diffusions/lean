import SqrtDiffusion.Algorithm.Execution.EulerRetainedTransport
import SqrtDiffusion.Tests.GaussianProbeGeometry

/-! # Genuine-start Euler transport for fine nominal points

Fine steps have no acceptance tests. Actual PSD covariance geometry and the
integrability-bearing starting moment alone supply the density budget. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The earlier genuine moment, without a statistical acceptance predicate. -/
def fineEulerStartGood (s D : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | Posterior.PosteriorExpMoment prior s z (1 / 32) D}

theorem measurableSet_fineEulerStartGood (s D : ℝ) : MeasurableSet (fineEulerStartGood prior s D) := by
  simpa only [fineEulerStartGood, NominalMomentBad, Set.compl_ofPred, not_not] using
    (measurableSet_nominalMomentBad_fixed prior s D).compl

theorem fineEulerStart_covariance {s D : ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ fineEulerStartGood prior s D) :
    Matrix.trace (Posterior.channelCovMat prior s z) ≤ 32 * D ∧
      Posterior.frobeniusSq (Posterior.channelCovMat prior s z) ≤ (32 * D) ^ 2 := by
  classical
  have ht := posteriorTrace_le_of_nominalMoment prior hz
  have hf := Tests.psd_frobenius_le_trace (Posterior.channelCovMat prior s z)
    (Posterior.channelCovMat_posSemidef prior s z)
  have hn : 0 ≤ Posterior.frobeniusSq (Posterior.channelCovMat prior s z) := by
    unfold Posterior.frobeniusSq; positivity
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (Posterior.frobeniusSq (Posterior.channelCovMat prior s z))
  refine ⟨ht, ?_⟩
  nlinarith

def fineEulerNominalBudget (tau D : ℝ) : ℝ :=
  (Real.exp tau - 1) ^ 2 / 2 * (32 * D + (32 * D) ^ 2)

theorem fineEulerStart_distortion {s tau D : ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ fineEulerStartGood prior s D) :
    (Real.exp tau - 1) ^ 2 / 2 *
      (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ fineEulerNominalBudget tau D :=
  mul_le_mul_of_nonneg_left (add_le_add (fineEulerStart_covariance prior hz).1
    (fineEulerStart_covariance prior hz).2) (by positivity)

def fineEulerRetained (s D : ℝ) (z : H → EuclideanSpace ℝ ι) (A : Set H) : Set H :=
  A ∩ z ⁻¹' fineEulerStartGood prior s D

theorem measurableSet_fineEulerRetained (s D : ℝ) (z : H → EuclideanSpace ℝ ι)
    (A : Set H) (hz : Measurable z) (hA : MeasurableSet A) :
    MeasurableSet (fineEulerRetained prior s D z A) :=
  hA.inter (hz (measurableSet_fineEulerStartGood prior s D))

theorem fineEuler_startProjection_le (μ : Measure H) (s D : ℝ)
    (z : H → EuclideanSpace ℝ ι) (A : Set H) (hz : Measurable z)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (fineEulerRetained prior s D z A)).map z ≤
      (Channel.outputLaw prior s).restrict (fineEulerStartGood prior s D) :=
  retainedProjection_le_restrict μ _ z hz A _ _ (measurableSet_fineEulerStartGood prior s D)
    Set.inter_subset_left Set.inter_subset_right hdom

theorem fineEuler_image_le (hprior : MemLp id 2 prior) (μ : Measure H) (s tau D : ℝ)
    (z : H → EuclideanSpace ℝ ι) (A : Set H) (hz : Measurable z) (htau : 0 ≤ tau)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (fineEulerRetained prior s D z A)).map
      (fun w => Posterior.eulerMap prior s tau (z w)) ≤
      ENNReal.ofReal (Real.exp (fineEulerNominalBudget tau D)) • Channel.outputLaw prior (s + tau) := by
  classical
  have he := Posterior.measurable_eulerMap prior hprior s tau
  have hp := Measure.map_mono (fineEuler_startProjection_le prior μ s D z A hz hdom) he
  rw [Measure.map_map he hz] at hp
  exact hp.trans (Oracle.eulerMap_pushforward_le prior hprior s tau htau
    (measurableSet_fineEulerStartGood prior s D) le_rfl (fun _ hx => fineEulerStart_distortion prior hx))

end SqrtDiffusion.Algorithm.Execution
