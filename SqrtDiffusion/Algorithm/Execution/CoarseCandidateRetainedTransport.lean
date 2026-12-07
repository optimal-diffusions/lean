import SqrtDiffusion.Algorithm.Execution.CoarseCandidatePushforward
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHistory

/-! # Literal measurable-start retained laws and physical coarse row transport

Here histories are starting points themselves. Measurable original seed arrays
include fixed seeds and measurable start-dependent arrays. The actual retained
event is measurable; no projection-image measurability or seed integration is
assumed. All restrictions remain unnormalized.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (g0 g1 : EuclideanSpace ℝ ι → Fin J → EuclideanSpace ℝ ι)
variable (gs : EuclideanSpace ℝ ι → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (A : Set (EuclideanSpace ℝ ι)) (hA : MeasurableSet A)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ≤Channel.outputLaw prior s)
include hprior h0 h1 hgs p h3 hC heps hepsL hA hμ

/-- Concrete retained starting points have a proved measurable event and paid candidate image. -/
theorem coarseCandidate_kept_image_le (m : ℕ) (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    (μ.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A)).map
      (canonicalCoarsePicard prior hJ s h (k.val+1) u)≤
      ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ J b/h)*(u-s)+1)) • Channel.outputLaw prior u := by
  apply coarseCandidate_pushforward_carrier prior hprior hJ s h Cstar eps L b d1 id g0 g1 gs
    p h3 hC heps hepsL m hm k hk u hu
    (measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A
      measurable_id h0 h1 hgs hA) ?_ μ hμ
  intro x hx
  exact ⟨x,hx.2,rfl⟩

/-- Retaining the full actual execution record does not normalize its transported law. -/
theorem coarseCandidate_record_image_le (m : ℕ) (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    (coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A μ).map
      (fun r => canonicalCoarsePicard prior hJ s h (k.val+1) u r.1)≤
      ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ J b/h)*(u-s)+1)) • Channel.outputLaw prior u := by
  have hp := measurable_canonicalCoarsePicard prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) (k.val+1) u
  change (coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A μ).map
    ((canonicalCoarsePicard prior hJ s h (k.val+1) u) ∘ Prod.fst)≤_
  rw [← Measure.map_map hp (measurable_fst :
      Measurable (Prod.fst : CoarseEulerRecord (EuclideanSpace ℝ ι) J ι → EuclideanSpace ℝ ι)),
    coarseTrajectoryLaw_recover prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A
      measurable_id h0 h1 hgs μ]
  exact coarseCandidate_kept_image_le prior hprior hJ s h Cstar eps L b d1 g0 g1 gs h0 h1 hgs
    p h3 hC heps hepsL A hA μ hμ m hm k hk u hu

/-- Physical current-row point domination on the original full record, for every non-Euler row. -/
theorem coarseCandidate_record_raw_image_le (m : ℕ) (hm0 : 1≤m) (hm : m<J) (i j : Fin J) :
    (coarseTrajectoryLaw prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A μ).map
      (fun r => (coarsePicardRawEvent m i j r).1.point)≤
      ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ J b/h)*(coarseNode hJ s h i j-s)+1)) •
        Channel.outputLaw prior (coarseNode hJ s h i j) := by
  rw [coarseTrajectoryLaw_point_map prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A
    measurable_id h0 h1 hgs μ hA (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) hm i j,
    Measure.map_id]
  have hu : coarseNode hJ s h i j∈Set.Icc s (s+h) := directCoarseNode_mem hJ s p.step_pos (i,j)
  let k : Fin J := ⟨m-1,by omega⟩
  have hb := coarseCandidate_kept_image_le prior hprior hJ s h Cstar eps L b d1 g0 g1 gs h0 h1 hgs
    p h3 hC heps hepsL A hA μ hμ m hm.le k (Nat.sub_le _ _)
    (coarseNode hJ s h i j) hu
  simpa only [k,Nat.sub_add_cancel hm0] using hb

end SqrtDiffusion.Algorithm.Execution
