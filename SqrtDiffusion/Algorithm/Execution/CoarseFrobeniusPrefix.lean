import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusMoment
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusCovariance
import SqrtDiffusion.Parameters.CoarseFrobeniusMargins

/-! # Concrete pointwise application of the finite-horizon Frobenius supplier

G_m supplies rows r≤m; the derivative recurrence therefore reaches n≤m+1.
The upper bound n≤J keeps the final mathematical output distinct from score rows.
This differentiates the seed-free canonical map, never a branching record selector. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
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

/-- Every numerical and nodal premise is derived from the actual source prefix. -/
theorem coarseFrobenius_prefix (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h n u)
      (coarsePicardPerturbationDeriv prior hJ s h n u (z w)) (z w) ∧
    clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u (z w))≤1/4 ∧
    ‖coarsePicardPerturbationDeriv prior hJ s h n u (z w)‖≤1/2 := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hs := coarseFrobenius_start_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have hnodes := coarseFrobenius_node_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm
  have hM : 0≤7584*L := mul_nonneg (by norm_num) p.tolerance_pos.le
  have hb : HasFDerivAt (coarsePicardPerturbation prior hJ s h n u)
      (coarsePicardPerturbationDeriv prior hJ s h n u (z w)) (z w) ∧
      clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u (z w))≤1/4 := by
    obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
    have hmarg := p.frobenius_margins
    simp only [Nat.add_sub_cancel] at hmarg
    exact coarsePicardPerturbation_hasFDerivAt_frobenius_quarter_log_simple
      (by omega) prior hp s h (z w) (m+1) p.step_pos hmarg.1 hM hM hs.1 hs.2
      (fun r hr ij => (hnodes r (by omega) ij).1)
      (fun r hr ij => (hnodes r (by omega) ij).2)
      hmarg.2.1 n (hn.trans (min_le_left _ _)) u hu hmarg.2.2
  refine ⟨hb.1,hb.2,(norm_le_sqrt_clmFrobeniusSq _).trans ?_⟩
  exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [hb.2]⟩

/-- The Jacobian is Euler plus the bounded perturbation derivative, not identity plus it. -/
theorem coarseFrobenius_canonical (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior hJ s h n u)
      (canonicalCoarseJacobian prior hJ s h n u (z w)) (z w) ∧
    clmFrobeniusSq (canonicalCoarseJacobian prior hJ s h n u (z w) - eulerJacobian prior s (u-s) (z w))≤1/4 ∧
    ‖canonicalCoarseJacobian prior hJ s h n u (z w) - eulerJacobian prior s (u-s) (z w)‖≤1/2 := by
  have hc := coarseFrobenius_prefix prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn u hu
  exact ⟨hasFDerivAt_canonicalCoarsePicard prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) n u (z w),hc.2⟩
end SqrtDiffusion.Algorithm.Execution
