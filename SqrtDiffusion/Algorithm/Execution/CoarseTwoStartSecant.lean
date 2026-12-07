import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounded complex secants along the actual spatial chord -/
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
include hn

/-- The actual first-reference endpoint secant, with its exact |exp(u-s)|² scaling.
No equality with a separately based second-start continuation is asserted. -/
theorem coarseTwoStart_chord_secant
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    ‖channelComplexTiltMean prior s (z (w false))
        (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q 1 u)-
      channelComplexTiltMean prior s (z (w false))
        (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q 0 u)‖ ≤
      768*L*‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
          coarsePicardComplexPoint prior hJ s h (z (w false)) n q u‖ := by
  let A := coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
    coarsePicardComplexPoint prior hJ s h (z (w false)) n q u
  let f' := fun lam : ℝ => (Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
    (complexCenteredSecondMoment (Channel.posterior prior s (z (w false)))
      (channelComplexTiltDensity prior s (z (w false))
        (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u))
      (fun y => Real.exp s • y)) A
  have hf (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => channelComplexTiltMean prior s (z (w false))
        (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q t u))
        (f' lam) (Icc (0:ℝ) 1) lam :=
    (coarseTwoStart_chord_hasDerivAt prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).hasDerivWithinAt
  have hb (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      ‖f' lam‖≤768*L*‖Complex.exp (u-(s:ℂ))‖^2*‖A‖ := by
    have hc := coarseTwoStart_chord_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
    have ha := (norm_complexMatrixAction_le _ A).trans
      (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))
    dsimp only [f']
    rw [norm_smul,norm_pow]
    calc
      _ ≤ ‖Complex.exp (u-(s:ℂ))‖^2 * (768*L*‖A‖) :=
        mul_le_mul_of_nonneg_left ha (sq_nonneg _)
      _ = _ := by ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simpa only [sub_zero,norm_one,mul_one] using hh

include q in
/-- The separate canonical startup secant has time factor one. -/
theorem coarseTwoStart_chord_startup_secant (hp : MemLp id 2 prior) :
    ‖channelComplexTiltMean prior s (z (w false))
        (channelComplexRealParameter 0 (z (w true)-z (w false)))-
      channelComplexTiltMean prior s (z (w false)) (channelComplexRealParameter 0 0)‖ ≤
      768*L*‖z (w true)-z (w false)‖ := by
  let A := realEuclideanComplexification (z (w true)-z (w false))
  let f' := fun lam : ℝ => complexMatrixAction
    (complexCenteredSecondMoment (Channel.posterior prior s (z (w false)))
      (channelComplexTiltDensity prior s (z (w false))
        (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))))
      (fun y => Real.exp s • y)) A
  have hf (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t : ℝ => channelComplexTiltMean prior s (z (w false))
        (channelComplexRealParameter 0 (t • (z (w true)-z (w false)))))
        (f' lam) (Icc (0:ℝ) 1) lam :=
    (coarseTwoStart_chord_startup_hasDerivAt prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp).hasDerivWithinAt
  have hb (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
      ‖f' lam‖≤768*L*‖z (w true)-z (w false)‖ := by
    have hc := coarseTwoStart_chord_startup_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
    have ha := (norm_complexMatrixAction_le _ A).trans
      (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))
    simpa only [A,realEuclideanComplexification.norm_map] using ha
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simpa only [sub_zero,norm_one,mul_one,one_smul,zero_smul] using hh

end SqrtDiffusion.Algorithm.Execution
