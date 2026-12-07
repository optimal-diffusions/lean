import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusPrefix

/-! # Source-prefix pointwise density reduction for the real candidate

The unchanged earlier-good prefix supplies the Frobenius-quarter guard.
The density exponent contains an explicit finite sum of posterior trace data;
there is no assumed bound on that sum and no claim of constant domination.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

/-- The explicit nonnegative quadratic remainder in the perturbed Euler density lemma. -/
def coarseDensityRemainder (n : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  4 * ((u-s)^2 * Matrix.trace (channelCovMat prior s z) +
    (u-s)^2 * frobeniusSq (channelCovMat prior s z) +
    ‖coarsePicardPerturbation prior hJ s h n u z‖^2 +
    clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z))

/-- The quadratic remainder is nonnegative in every finite dimension, including dimension zero. -/
theorem coarseDensityRemainder_nonneg (n : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ coarseDensityRemainder prior hJ s h n u z := by
  have ht := (channelCovMat_posSemidef prior s z).trace_nonneg
  have hc := frobeniusSq_nonneg (channelCovMat prior s z)
  have hd := frobeniusSq_nonneg (clmMatrix (coarsePicardPerturbationDeriv prior hJ s h n u z))
  unfold coarseDensityRemainder clmFrobeniusSq
  positivity

private theorem coarsePicard_pointwise_density_of_frobenius
    (n : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι)
    (h0 : 0≤u-s) (h1 : u-s≤1)
    (hD : clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z)≤1/4) :
    0 < (canonicalCoarseJacobian prior hJ s h n u z).det ∧
    Real.log (Channel.outputDensity prior s z /
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h n u z) *
        (canonicalCoarseJacobian prior hJ s h n u z).det)) ≤
      ⟪z-Channel.posteriorMean prior s z, coarsePicardPerturbation prior hJ s h n u z⟫ -
      Channel.operatorTrace (coarsePicardPerturbationDeriv prior hJ s h n u z) +
      coarseDensityRemainder prior hJ s h n u z := by
  have hpoint : channelEulerPoint prior s (u-s) z
      (coarsePicardPerturbation prior hJ s h n u z) =
        canonicalCoarsePicard prior hJ s h n u z := by
    rw [channelEulerPoint_eq_eulerMap_add, ← canonicalCoarsePicard_eq_euler_add]
  have hjac : eulerJacobian prior s (u-s) z +
      coarsePicardPerturbationDeriv prior hJ s h n u z =
        canonicalCoarseJacobian prior hJ s h n u z := by
    unfold coarsePicardPerturbationDeriv
    abel
  have hp := (outputDensity_le_perturbedEulerPoint prior s (u-s) h0 h1 z
    (coarsePicardPerturbation prior hJ s h n u z)
    (coarsePicardPerturbationDeriv prior hJ s h n u z) hD).1
  have hl := log_outputDensity_div_le_perturbedEulerPoint prior s (u-s) h0 h1 z
    (coarsePicardPerturbation prior hJ s h n u z)
    (coarsePicardPerturbationDeriv prior hJ s h n u z) hD
  rw [hjac] at hp
  rw [hjac,hpoint,add_sub_cancel] at hl
  exact ⟨hp,hl⟩

variable {H : Type*}
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The actual source prefix discharges the determinant and pointwise-density guard. -/
theorem coarseSignedDensity_prefix (hm : m≤J) (k : ℕ) (hk : k+1≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0 < (canonicalCoarseJacobian prior hJ s h (k+1) u (z w)).det ∧
    Real.log (Channel.outputDensity prior s (z w) /
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k+1) u (z w)) *
        (canonicalCoarseJacobian prior hJ s h (k+1) u (z w)).det)) ≤
      linOp (directCoarseCoeff hJ s h)
        (fun a => canonicalCoarseTraceData prior hJ s h k (directCoarseNode hJ s h a) (z w)) u +
      coarseDensityRemainder prior hJ s h (k+1) u (z w) := by
  have hD := (coarseFrobenius_prefix prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm (k+1) hk u hu).2.1
  have hd := coarsePicard_pointwise_density_of_frobenius prior hJ s h (k+1) u (z w)
    (by linarith [hu.1]) (by linarith [hu.2,p.frobenius_step_le_half]) hD
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) p.step_pos] at hd
  exact hd

end SqrtDiffusion.Algorithm.Execution
