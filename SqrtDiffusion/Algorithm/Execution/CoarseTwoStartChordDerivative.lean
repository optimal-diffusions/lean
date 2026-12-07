import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordMoments
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordAffine

/-! # Actual spatial-chord derivatives from original two endpoint histories -/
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

/-- The genuine actual chord derivative, derived from weighted differentiation at every
point of the segment. No intermediate good-history assumption is introduced. -/
theorem coarseTwoStart_chord_hasDerivAt
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    HasDerivAt (fun t : ℝ => channelComplexTiltMean prior s (z (w false))
      (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q t u))
      ((Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s (z (w false)))
          (channelComplexTiltDensity prior s (z (w false))
            (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u))
          (fun y => Real.exp s • y))
        (coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
          coarsePicardComplexPoint prior hJ s h (z (w false)) n q u)) lam := by
  have hid := coarseTwoStart_chord_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hcov := coarseTwoStart_chord_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hexp := coarseTwoStart_chord_weighted_exp_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z (w false))
    (coarseTwoStartResidual prior s (fun j => z (w j)) lam)
    (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u)
    (coarsePicardComplexPoint prior hJ s h (z (w true)) n q u-
      coarsePicardComplexPoint prior hJ s h (z (w false)) n q u)
    (by norm_num : (0:ℝ)<1/320) hid.raw_partition_ne_zero hcov hexp
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoStartChordParameter_affine prior hJ s h (fun j => z (w j)) n q lam t u]

include q in
/-- Separate startup derivative: this is the canonical starting chord, not a panel extension. -/
theorem coarseTwoStart_chord_startup_hasDerivAt (hp : MemLp id 2 prior) :
    HasDerivAt (fun t : ℝ => channelComplexTiltMean prior s (z (w false))
      (channelComplexRealParameter 0 (t • (z (w true)-z (w false)))))
      (complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s (z (w false)))
          (channelComplexTiltDensity prior s (z (w false))
            (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))))
          (fun y => Real.exp s • y))
        (realEuclideanComplexification (z (w true)-z (w false)))) lam := by
  have hid := coarseTwoStart_chord_startup_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hcov := coarseTwoStart_chord_startup_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hexp := coarseTwoStart_chord_startup_weighted_exp_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s (z (w false))
    (coarseTwoStartResidual prior s (fun j => z (w j)) lam)
    (channelComplexRealParameter 0 (lam • (z (w true)-z (w false))))
    (realEuclideanComplexification (z (w true)-z (w false)))
    (by norm_num : (0:ℝ)<1/160) hid.raw_partition_ne_zero hcov hexp
  simp only [channelComplexRealParameter,Complex.ofReal_zero,Complex.exp_zero,one_pow,one_smul] at hd
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoStartStartupParameter_affine (fun j => z (w j)) lam t]
    rfl

end SqrtDiffusion.Algorithm.Execution
