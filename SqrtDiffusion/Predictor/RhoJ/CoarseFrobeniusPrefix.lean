import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Parameters.CoarseFrobeniusMargins
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusPrefix
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Concrete pointwise application of the finite-horizon Frobenius supplier

G_m supplies rows r≤m; the derivative recurrence therefore reaches n≤m+1.
The upper bound n≤J keeps the final mathematical output distinct from score rows.
This differentiates the seed-free canonical map, never a branching record selector. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- Every numerical and nodal premise is derived from the actual source prefix. -/
theorem coarseFrobenius_prefix (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h n u)
      (coarsePicardPerturbationDeriv prior hJ s h n u z) z ∧
    clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z)≤1/4 ∧
    ‖coarsePicardPerturbationDeriv prior hJ s h n u z‖≤1/2 := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hs := coarseFrobenius_start_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  have hnodes := coarseFrobenius_node_covariance cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm
  have hM : 0≤7584*L := mul_nonneg (by norm_num) p.tolerance_pos.le
  have hb : HasFDerivAt (coarsePicardPerturbation prior hJ s h n u)
      (coarsePicardPerturbationDeriv prior hJ s h n u z) z ∧
      clmFrobeniusSq (coarsePicardPerturbationDeriv prior hJ s h n u z)≤1/4 := by
    obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
    have hmarg := p.frobenius_margins
    simp only [Nat.add_sub_cancel] at hmarg
    exact coarsePicardPerturbation_hasFDerivAt_frobenius_quarter_log_simple
      (by omega) prior hp s h z (m+1) p.step_pos hmarg.1 hM hM hs.1 hs.2
      (fun r hr ij => (hnodes r (by omega) ij).1)
      (fun r hr ij => (hnodes r (by omega) ij).2)
      hmarg.2.1 n (hn.trans (min_le_left _ _)) u hu hmarg.2.2
  refine ⟨hb.1,hb.2,(norm_le_sqrt_clmFrobeniusSq _).trans ?_⟩
  exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [hb.2]⟩

end SqrtDiffusion.RhoJ
