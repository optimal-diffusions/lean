import SqrtDiffusion.Algorithm.Execution.CoarseDensityRemainder

/-! # Paid pointwise Jacobian-weighted real-candidate density distortion

This pointwise inequality is not a restricted-pushforward theorem. Both the
actual derivative and positive determinant are explicit.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The original good prefix pays the full pointwise logarithmic density distortion. -/
theorem coarseCandidateDensity_log (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior hJ s h (k.val+1) u)
      (canonicalCoarseJacobian prior hJ s h (k.val+1) u (z w)) (z w) ∧
    0<(canonicalCoarseJacobian prior hJ s h (k.val+1) u (z w)).det ∧
    Real.log (Channel.outputDensity prior s (z w)/
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k.val+1) u (z w))*
        (canonicalCoarseJacobian prior hJ s h (k.val+1) u (z w)).det))≤
      lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s)+1 := by
  have hnext : k.val+1≤min (m+1) J := by omega
  have hd := coarseSignedDensity_prefix prior hJ s h hprior Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k.val hnext u hu
  have hs := coarseCompleteTrace_next prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk u hu
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) p.step_pos] at hs
  have hr := coarseDensityRemainder_le_one prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm (k.val+1) hnext u hu
  refine ⟨hasFDerivAt_canonicalCoarsePicard prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) _ u (z w),hd.1,?_⟩
  exact hd.2.trans (add_le_add ((le_abs_self _).trans hs) hr)

/-- Exponentiation uses the actual positive output density and determinant. -/
theorem coarseCandidateDensity_pointwise (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0<(canonicalCoarseJacobian prior hJ s h (k.val+1) u (z w)).det ∧
    Channel.outputDensity prior s (z w)≤
      Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s)+1)*
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k.val+1) u (z w))*
        (canonicalCoarseJacobian prior hJ s h (k.val+1) u (z w)).det) := by
  have hd := (coarseCandidateDensity_log prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk u hu).2
  have hden := mul_pos (Channel.outputDensity_pos prior u
    (canonicalCoarsePicard prior hJ s h (k.val+1) u (z w))) hd.1
  exact ⟨hd.1,(div_le_iff₀ hden).1 ((Real.log_le_iff_le_exp
    (div_pos (Channel.outputDensity_pos prior s (z w)) hden)).1 hd.2)⟩

end SqrtDiffusion.Algorithm.Execution
