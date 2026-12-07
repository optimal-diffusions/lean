import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryInjectivity
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistory
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Genuine whole-segment change of variables on the original measurable keep set -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (g0 g1 : EuclideanSpace ℝ ι → Fin J → EuclideanSpace ℝ ι)
variable (gs : EuclideanSpace ℝ ι → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (A : Set (EuclideanSpace ℝ ι)) (hA : MeasurableSet A)
include hprior h0 h1 hgs p h3 hC heps hepsL hA

omit [DecidableEq ι] in
/-- The actual auxiliary image of the literal measurable-start keep set is measurable. -/
theorem coarseAuxiliarySegment_kept_image_measurable (m : ℕ) (hm : m≤J)
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    MeasurableSet ((coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ) ''
      coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hS := measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1)
    id g0 g1 gs m A measurable_id h0 h1 hgs hA
  have hi := coarseAuxiliarySegment_injOn_goodPrefix prior hJ s h Cstar eps L b d1
    id g0 g1 gs m p h3 hC heps hepsL hm hp k hk a θ hθ
  exact measurable_image_of_fderivWithin hS
    (fun x _ => (hasFDerivAt_coarseAuxiliarySegment prior hJ s h Cstar hp (k,a) θ x).hasFDerivWithinAt)
    (hi.mono (by intro x hx; exact ⟨x,hx.2,rfl⟩))

/-- Exact unnormalized positive-Jacobian pushforward for the original auxiliary map.
The determinant is positive on the keep set only; the density is not globally simplified. -/
theorem coarseAuxiliarySegment_kept_jacobian_pushforward (m : ℕ) (hm : m≤J)
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    ((volume.restrict
        (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A)).withDensity
      (fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det)).map
      (coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ) =
    volume.restrict ((coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ) ''
      coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hS := measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1)
    id g0 g1 gs m A measurable_id h0 h1 hgs hA
  have hi := coarseAuxiliarySegment_injOn_goodPrefix prior hJ s h Cstar eps L b d1
    id g0 g1 gs m p h3 hC heps hepsL hm hp k hk a θ hθ
  have hweight : (fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det) =ᵐ[
      volume.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A)]
      (fun x => ENNReal.ofReal |(coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det|) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hd := coarseAuxiliarySegment_det_pos prior hJ s h Cstar eps L b d1
      id g0 g1 gs x m hx.2 p h3 hC heps hepsL hm k hk a hθ
    change 0<(coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det at hd
    rw [abs_of_pos hd]
  rw [withDensity_congr_ae hweight]
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume hS.nullMeasurableSet
    (fun x _ => (hasFDerivAt_coarseAuxiliarySegment prior hJ s h Cstar hp (k,a) θ x).hasFDerivWithinAt)
    (hi.mono (by intro x hx; exact ⟨x,hx.2,rfl⟩))

end SqrtDiffusion.Algorithm.Execution
