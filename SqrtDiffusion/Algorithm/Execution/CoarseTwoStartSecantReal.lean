import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartSecant

/-! # Existing posterior means on real panels and separate startup -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Every real panel restriction is the existing mean at the canonical real chord. -/
theorem channelMean_coarseTwoStartChord_real (hJ : 2≤J) (s h : ℝ) (hh : 0<h)
    (x : Bool → EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (lam : ℝ)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    channelComplexTiltMean prior s (x false)
      (coarseTwoStartChordParameter prior hJ s h x n q lam (t:ℂ)) =
      realEuclideanComplexification
        (Channel.posteriorMean prior t ((1-lam) • canonicalCoarsePicard prior hJ s h n t (x false)+
          lam • canonicalCoarsePicard prior hJ s h n t (x true))) := by
  rw [coarseTwoStartChordParameter_real prior hJ s h hh x n q lam ht,channelComplexTiltMean_real]
  have he (X : EuclideanSpace ℝ ι) :
      channelEulerPoint prior s (t-s) (x false)
        (channelPosteriorPairDisplacement prior s t (x false) X)=X := by
    unfold channelEulerPoint channelPosteriorPairDisplacement
    module
  rw [he,add_sub_cancel]

/-- Startup is the genuine starting spatial chord, independent of any panel extension. -/
theorem channelMean_coarseTwoStartChord_startup (s : ℝ)
    (x : Bool → EuclideanSpace ℝ ι) (lam : ℝ) :
    channelComplexTiltMean prior s (x false)
      (channelComplexRealParameter 0 (lam • (x true-x false))) =
      realEuclideanComplexification (Channel.posteriorMean prior s
        ((1-lam) • x false+lam • x true)) := by
  rw [channelComplexTiltMean_real,add_zero]
  congr 2
  simp only [channelEulerPoint,Real.exp_zero,sub_self,zero_smul,add_zero]
  module

variable {H : Type*}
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
variable (n : ℕ) (hn : n≤m) (q : Fin J)
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn q

/-- The startup secant is a bound on the original posterior means. -/
theorem coarseTwoStart_starting_mean_secant (hp : MemLp id 2 prior) :
    ‖Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))‖≤
      768*L*‖z (w true)-z (w false)‖ := by
  have hc := coarseTwoStart_chord_startup_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp
  have h1 := channelMean_coarseTwoStartChord_startup prior s (fun j => z (w j)) 1
  have h0 := channelMean_coarseTwoStartChord_startup prior s (fun j => z (w j)) 0
  simp only [one_smul,sub_self,zero_smul,zero_add] at h1
  simp only [zero_smul,sub_zero,one_smul,add_zero] at h0
  rw [h1,h0,←map_sub,realEuclideanComplexification.norm_map] at hc
  exact hc

end SqrtDiffusion.Algorithm.Execution
