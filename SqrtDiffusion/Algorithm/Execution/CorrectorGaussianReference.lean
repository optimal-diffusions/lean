import SqrtDiffusion.Algorithm.Execution.CorrectorExactDrift
import SqrtDiffusion.Oracle.EstimateLikelihood

/-! # Actual corrector Gaussian-reference query and conditional Lp control

The adjusted anchor and deterministic guiding discrepancy remain explicit.
This module does not supply the nearby-time predictor derivative estimate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution

variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h eta : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

def correctorReferencePrecision (eta tau : ℝ) : ℝ := Real.exp (2 * eta * tau) - 1

def correctorReferenceAnchor (tau : ℝ) : EuclideanSpace ℝ ι :=
  (correctorReferencePrecision eta tau)⁻¹ •
    (Real.exp (eta * tau) • correctorGuide hJ s h eta z m stored (s + tau) -
      correctorStoredEval hJ s h z m stored (s + (1 - eta) * tau))

lemma correctorReferencePrecision_pos {eta tau : ℝ} (heta : 0 < eta) (htau : 0 < tau) :
    0 < correctorReferencePrecision eta tau := by
  unfold correctorReferencePrecision
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

lemma correctorReferencePrecision_scale (eta tau : ℝ) :
    Oracle.queryScale (correctorReferencePrecision eta tau) = Real.exp (eta * tau) := by
  unfold Oracle.queryScale correctorReferencePrecision
  rw [show 1 + (Real.exp (2 * eta * tau) - 1) = Real.exp (2 * eta * tau) by ring]
  have he : Real.exp (2 * eta * tau) = (Real.exp (eta * tau)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

/-- Literal query identity at positive physical time, before any law transport. -/
theorem correctorQueryPoint_referenceGaussian {eta tau : ℝ}
    (heta : 0 < eta) (htau : 0 < tau) (g : EuclideanSpace ℝ ι) :
    correctorQueryPoint hJ s h eta z m stored (correctorClock eta tau)
      (Real.sqrt (correctorReferencePrecision eta tau) • g) =
    Oracle.estimateQuery (correctorReferencePrecision eta tau)
      (correctorStoredEval hJ s h z m stored (s + (1 - eta) * tau))
      (correctorReferenceAnchor hJ s h eta z m stored tau) g := by
  have ha := (correctorReferencePrecision_pos heta htau).ne'
  simp only [correctorQueryPoint, correctorQueryTime, correctorInverseClock_clock heta,
    Oracle.estimateQuery, correctorReferenceAnchor, smul_smul,
    mul_inv_cancel₀ ha, one_smul, add_sub_cancel]
  rw [correctorReferencePrecision_scale]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
  rw [← Real.exp_neg]
  congr 2
  ring

lemma correctorReferenceQueryTime (eta tau s : ℝ) :
    s + (1 - eta) * tau + Real.log (Oracle.queryScale (correctorReferencePrecision eta tau)) =
      s + tau := by
  rw [correctorReferencePrecision_scale, Real.log_exp]
  ring

/-- Zero clock is evaluated directly, without dividing by zero precision. -/
theorem correctorQueryPoint_zero_reference (g : EuclideanSpace ℝ ι) :
    correctorQueryPoint hJ s h eta z m stored 0
      (Real.sqrt (correctorReferencePrecision eta 0) • g) =
      correctorGuide hJ s h eta z m stored s := by
  simp [correctorQueryPoint, correctorQueryTime, correctorReferencePrecision]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Exact normalized posterior expression for the actual reference drift. -/
theorem correctorUnclippedDrift_referenceGaussian {eta tau : ℝ}
    (heta : 0 < eta) (htau : 0 < tau) (g : EuclideanSpace ℝ ι) :
    correctorUnclippedDrift hJ s h eta z m stored prior (correctorClock eta tau)
      (Real.sqrt (correctorReferencePrecision eta tau) • g) =
    (1 + eta) •
      (Oracle.exactEstimateAtAnchor prior (s + (1 - eta) * tau)
        (correctorReferencePrecision eta tau)
        (correctorStoredEval hJ s h z m stored (s + (1 - eta) * tau))
        (correctorReferenceAnchor hJ s h eta z m stored tau) g -
        (Real.exp (eta * tau))⁻¹ • correctorGuidingMean hJ s h eta z m stored (s + tau)) := by
  unfold correctorUnclippedDrift
  rw [correctorQueryPoint_referenceGaussian hJ s h z m stored heta htau]
  simp only [correctorQueryTime, correctorInverseClock_clock heta]
  unfold Oracle.exactEstimateAtAnchor
  rw [correctorReferenceQueryTime, correctorReferencePrecision_scale]
  rw [show -eta * tau = -(eta * tau) by ring, Real.exp_neg]
  module

/-- Existing likelihood control composed with the literal corrector query.
All anchor, posterior-tail, and deterministic guide-discrepancy inputs are explicit. -/
theorem correctorUnclippedDrift_referenceGaussian_memLp_bound {eta tau : ℝ}
    (heta : 0 < eta) (htau : 0 < tau) (p c K R D : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R) :
    let a := correctorReferencePrecision eta tau
    let u := s + (1 - eta) * tau
    let x := correctorStoredEval hJ s h z m stored u
    let beta := correctorReferenceAnchor hJ s h eta z m stored tau
    let d := Channel.posteriorMean prior u x -
      (Real.exp (eta * tau))⁻¹ • correctorGuidingMean hJ s h eta z m stored (s + tau)
    a * p * R ^ 2 ≤ 1 / 4 → 8 * K / c ≤ R ^ 2 →
    ‖beta - Channel.posteriorMean prior u x‖ ≤ R →
    Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) →
    (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x) ≤ Real.exp K →
    ‖d‖ ≤ D →
    MemLp (fun g => correctorUnclippedDrift hJ s h eta z m stored prior
      (correctorClock eta tau) (Real.sqrt a • g)) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => correctorUnclippedDrift hJ s h eta z m stored prior
      (correctorClock eta tau) (Real.sqrt a • g)) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ((1 + eta) *
        (32 * (1 + 1 / c) * Real.sqrt (a * p) *
          (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
            Real.exp (-c * R ^ 2 / 8)) + D)) := by
  dsimp only
  intro hsmall hcut hanchor hexp hK hD
  let a := correctorReferencePrecision eta tau
  let u := s + (1 - eta) * tau
  let x := correctorStoredEval hJ s h z m stored u
  let beta := correctorReferenceAnchor hJ s h eta z m stored tau
  let d := Channel.posteriorMean prior u x -
    (Real.exp (eta * tau))⁻¹ • correctorGuidingMean hJ s h eta z m stored (s + tau)
  let F := fun g => Oracle.exactEstimateAtAnchor prior u a x beta g - Channel.posteriorMean prior u x
  let C := 32 * (1 + 1 / c) * Real.sqrt (a * p) *
    (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
      Real.exp (-c * R ^ 2 / 8))
  have hbase := Oracle.exactEstimateAtAnchor_memLp_bound prior u a p c K R
    (correctorReferencePrecision_pos heta htau) hp hc hK1 hR hsmall hcut x beta hanchor hexp hK
  have heq : (fun g => correctorUnclippedDrift hJ s h eta z m stored prior
      (correctorClock eta tau) (Real.sqrt a • g)) = (1 + eta) • (F + fun _ => d) := by
    funext g
    rw [correctorUnclippedDrift_referenceGaussian hJ s h z m stored prior heta htau]
    simp only [Pi.smul_apply, Pi.add_apply]
    congr 1
    dsimp [F, d]
    abel
  rw [heq]
  refine ⟨(hbase.1.add (memLp_const d)).const_smul (1 + eta), ?_⟩
  have hconst : eLpNorm (fun _ : EuclideanSpace ℝ ι => d) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal D := by
    rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hD
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD0 : 0 ≤ D := (norm_nonneg d).trans hD
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ 1 + eta)]
  calc
    _ ≤ ENNReal.ofReal (1 + eta) * (eLpNorm F (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (fun _ : EuclideanSpace ℝ ι => d) (ENNReal.ofReal p)
          (stdGaussian (EuclideanSpace ℝ ι))) := by
      gcongr
      exact eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    _ ≤ ENNReal.ofReal (1 + eta) * (ENNReal.ofReal C + ENNReal.ofReal D) := by
      gcongr
      · exact hbase.2
    _ = _ := by
      rw [← ENNReal.ofReal_add hC hD0, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + eta)]

end SqrtDiffusion.Algorithm.Execution
