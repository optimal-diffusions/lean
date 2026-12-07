import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChord
import SqrtDiffusion.Posterior.ChannelSpatialDifferentiation

/-! # Actual spatial-chord weighted exponential moments -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- A positive weighted neighborhood is supplied for the actual density, with the literal
Euler offset still present and without any new moment hypothesis. -/
theorem coarseTwoStart_chord_weighted_exp_moment
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖channelComplexTiltDensity prior s (z (w false))
      (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u) y‖ *
        Real.exp ((1/320)*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y))
      (Channel.posterior prior s (z (w false))) := by
  have hc := (coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound hJ s h Cstar p.step_pos h3 hC q hu)).1
  have hEta : (1/320:ℝ)+‖hullEulerOffset s h u‖≤1/160 := by
    nlinarith [p.two_start_offset_budget_one,norm_nonneg (hullEulerOffset s h u)]
  have hi := (coarseTwoStart_offset_exp_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp hEta).1
  have hid := coarseTwoStart_chord_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  exact hi.congr (hid.density_eq.mono fun y hy => by dsimp only; rw [hy])

include q in
/-- Startup has its own weighted neighborhood, independent of all panel membership. -/
theorem coarseTwoStart_chord_startup_weighted_exp_moment (hp : MemLp id 2 prior) :
    Integrable (fun y => ‖channelComplexTiltDensity prior s (z (w false))
      (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))) y‖ *
        Real.exp ((1/160)*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y))
      (Channel.posterior prior s (z (w false))) := by
  have hi := (coarseTwoStart_offset_startup_exp_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp).1
  have hid := coarseTwoStart_chord_startup_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  exact hi.congr (hid.density_eq.mono fun y hy => by dsimp only; rw [hy])

end SqrtDiffusion.Algorithm.Execution
