import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartSecantReal
import SqrtDiffusion.Posterior.ChannelComplexBaseChange

/-! The separately based actual second-start continuation equals the first-reference
spatial-chord endpoint, by exact posterior base change on the original panel ellipse. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The second endpoint is the second physical point in the first starting chart. -/
theorem coarseTwoStartChordParameter_one_eq_pointParameter (hJ : 2≤J) (s h : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (u : ℂ) :
    coarseTwoStartChordParameter prior hJ s h x n q 1 u =
      channelComplexPointParameter prior s (x false) (u-(s:ℂ))
        (coarsePicardComplexPoint prior hJ s h (x true) n q u) := by
  simp [coarseTwoStartChordParameter,coarseTwoStartChordPoint,channelComplexPointParameter]

/-- Each actual physical Picard point has its original own-start Euler displacement. -/
theorem channelComplexPointParameter_coarsePicardComplexPoint (hJ : 2≤J) (s h : ℝ)
    (x : EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (u : ℂ) :
    channelComplexPointParameter prior s x (u-(s:ℂ))
      (coarsePicardComplexPoint prior hJ s h x n q u) =
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x n) u) := by
  apply Prod.ext
  · rfl
  · dsimp only [channelComplexPointParameter,coarsePicardComplexPoint,hullComplexPoint]
    module

/-- The first endpoint already uses its own starting chart. -/
theorem coarseTwoStartChordParameter_zero_eq_own (hJ : 2≤J) (s h : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (u : ℂ) :
    coarseTwoStartChordParameter prior hJ s h x n q 0 u =
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (x false) n) u) := by
  have he : coarseTwoStartChordParameter prior hJ s h x n q 0 u =
      channelComplexPointParameter prior s (x false) (u-(s:ℂ))
        (coarsePicardComplexPoint prior hJ s h (x false) n q u) := by
    simp [coarseTwoStartChordParameter,coarseTwoStartChordPoint,channelComplexPointParameter]
  rw [he,channelComplexPointParameter_coarsePicardComplexPoint]

/-- Canonical startup is separately identified, without evaluating any panel continuation at s. -/
theorem channelComplexTiltMean_startup_rebase (s : ℝ) (x0 x1 : EuclideanSpace ℝ ι) :
    channelComplexTiltMean prior s x0 (channelComplexRealParameter 0 (x1-x0)) =
      channelComplexTiltMean prior s x1 (channelComplexRealParameter 0 0) := by
  rw [channelComplexTiltMean_real,channelComplexTiltMean_real]
  simp only [add_zero,channelEulerPoint,Real.exp_zero,sub_self,zero_smul,add_zero]
  have he : x0+(x1-x0)=x1 := by abel
  rw [he]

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
variable (n : ℕ) (hn : n≤m) (q : Fin J) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hu

/-- Exact actual-channel endpoint identity under only the accepted original hypotheses. -/
theorem coarseTwoStart_chord_second_channel_rebase (hp : MemLp id 2 prior) :
    channelComplexTiltMean prior s (z (w false))
      (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q 1 u) =
    channelComplexTiltMean prior s (z (w true))
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (z (w true)) n) u) := by
  have hid := coarseTwoStart_chord_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q 1 (by norm_num) u hu hp
  have hcov := coarseTwoStart_chord_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q 1 (by norm_num) u hu hp
  have hz := hid.raw_partition_ne_zero
  have hi := hid.raw_integrable
  have hy := hcov.integrable_complexified_signal
  rw [coarseTwoStartChordParameter_one_eq_pointParameter] at hz hi hy ⊢
  have he := channelComplexTiltMean_rebase prior s (z (w false)) (z (w true))
    (u-(s:ℂ)) (coarsePicardComplexPoint prior hJ s h (z (w true)) n q u) hz hi hy
  rw [channelComplexPointParameter_coarsePicardComplexPoint] at he
  exact he

/-- The endpoint is the existing separately based second-start panel continuation. -/
theorem coarseTwoStart_chord_second_continuation_rebase (hp : MemLp id 2 prior) :
    channelComplexTiltMean prior s (z (w false))
      (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q 1 u) =
    coarseHullMean prior J s h Cstar (z (w true))
      (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u := by
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  rw [coarseHullMean_eq_channel prior J s h Cstar _ _ q (by omega) p.step_pos (by linarith) u hς]
  exact coarseTwoStart_chord_second_channel_rebase prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp

/-- The accepted 768 L secant now compares the two separately based existing continuations. -/
theorem coarseTwoStart_separate_continuation_secant (hp : MemLp id 2 prior) :
    ‖coarseHullMean prior J s h Cstar (z (w true))
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) q u-
      coarseHullMean prior J s h Cstar (z (w false))
        (coarsePriorCoefficient prior hJ s h (z (w false)) n) q u‖ ≤
      768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
          coarsePicardComplexPoint prior hJ s h (z (w false)) n q u‖ := by
  have hs := coarseTwoStart_chord_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp
  rw [coarseTwoStart_chord_second_continuation_rebase prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q u hu hp] at hs
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  rw [coarseTwoStartChordParameter_zero_eq_own,
    ←coarseHullMean_eq_channel prior J s h Cstar _ _ q (by omega) p.step_pos (by linarith) u hς] at hs
  exact hs

end SqrtDiffusion.Algorithm.Execution
