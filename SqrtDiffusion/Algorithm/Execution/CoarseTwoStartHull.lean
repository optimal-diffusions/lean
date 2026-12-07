import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartComparison
import SqrtDiffusion.Posterior.TwoPointSectorPartition

/-! # Genuine combined complex normalization before the common Euler-offset tilt -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def coarseTwoStartHullPartition (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : ℂ :=
  twoPointPartition (Channel.posterior prior s (x false))
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (coarseTwoStartDensity prior hJ s h Cstar x n)

def coarseTwoStartHullDensity (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : EuclideanSpace ℝ ι → ℂ :=
  twoPointNormalizedDensity (Channel.posterior prior s (x false))
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (coarseTwoStartDensity prior hJ s h Cstar x n)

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
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStartHull_partition_control :
    ‖coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u-1‖≤
        12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) ∧
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b))≤1/2 ∧
      1/2≤‖coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u‖ := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun i => z (w i)) n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hb := norm_twoPointPartition_sub_one_le_twelve_sqrt_card_mul
    (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n)
    (coarseTwoStartDensity prior hJ s h Cstar (fun i => z (w i)) n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2) (false,none) (25/b)
    (fun i => coarseTwoStart_pair_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1) (fun i => (hw i).2)
  have hb' : ‖coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u-1‖≤
      12*Real.sqrt ((2+4*(J:ℝ)^2)*(25/b)) := by
    simpa only [coarseTwoStartHullPartition,card_coarseTwoStartFamily,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hb
  have hs := p.two_start_hull_normalization_budget
  refine ⟨hb',hs,?_⟩
  have ht := norm_sub_le
    (coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u)
    (coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u-1)
  simp only [sub_sub_cancel,norm_one] at ht
  linarith

theorem coarseTwoStartHull_density_control :
    coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u≠0 ∧
      Integrable (coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u)
        (Channel.posterior prior s (z (w false))) ∧
      (∫ y, coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u y
        ∂Channel.posterior prior s (z (w false)))=1 ∧
      (∀ y, ‖coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u y‖≤
        2*∑ i, (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i).re*
          coarseTwoStartDensity prior hJ s h Cstar (fun i => z (w i)) n i y) ∧
      (∫ y, ‖coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u y‖
        ∂Channel.posterior prior s (z (w false)))≤2 := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun i => z (w i)) n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hsum := sum_twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam
  have hZ := (coarseTwoStartHull_partition_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2
  have hnz : coarseTwoStartHullPartition prior hJ s h Cstar (fun i => z (w i)) n q lam u≠0 := by
    intro hz; rw [hz,norm_zero] at hZ; norm_num at hZ
  exact ⟨hnz,integrable_twoPointNormalizedDensity _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1),
    integral_twoPointNormalizedDensity_eq_one _ _ hnz,
    twoPointNormalizedDensity_norm_domination _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).2.2.1) hZ,
    integral_norm_twoPointNormalizedDensity_le_two _ _ hsum (fun i => (hw i).1)
      (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
      (fun i => (hd i).2.2.2.1) hZ⟩

theorem coarseTwoStartHull_covariance :
    complexFrobeniusNorm (complexCenteredSecondMoment (Channel.posterior prior s (z (w false)))
      (coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u)
      (fun y => Real.exp s • y))≤144*L := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun i => z (w i)) n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hc (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_signal_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs (w i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hi (i : Bool × Option (HullIndex J)) :
      MemLp (fun y => Real.exp s • y) 2 (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i) :=
    memLp_signal_posterior prior s _ _
  have hZ := (coarseTwoStartHull_partition_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2
  have hm' (i : Bool × Option (HullIndex J)) :
      ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i)-
        (∫ y, Real.exp s • y ∂Channel.posterior prior s (z (w false)))‖≤1*Real.sqrt (12*L) := by
    simpa only [one_mul,coarseTwoStartLaw,coarseHullVertexLaw,coarseHullVertex] using coarseTwoStart_pair_mean prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i (false,none)
  have hb := twoPoint_covariance_le_of_partition_bound
    (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n)
    (coarseTwoStartDensity prior hJ s h Cstar (fun i => z (w i)) n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1)
    (fun y => Real.exp s • y) (measurable_signal s) hi
    (∫ y, Real.exp s • y ∂Channel.posterior prior s (z (w false))) 1 (12*L)
    (by norm_num) (mul_nonneg (by norm_num) p.tolerance_pos.le) hc hm' hZ
  exact hb.trans_eq (by ring)

/-- Actual weighted first and second moments are integrable before any covariance bound is used. -/
theorem coarseTwoStartHull_weighted_moments :
    let μ := Channel.posterior prior s (z (w false))
    let Hd := coarseTwoStartHullDensity prior hJ s h Cstar (fun i => z (w i)) n q lam u
    let Y := fun y : EuclideanSpace ℝ ι => Real.exp s • y
    (∀ i, Integrable (fun y => Hd y*(Y y i : ℂ)) μ) ∧
      (∀ i j, Integrable (fun y => Hd y*(Y y i*Y y j : ℝ)) μ) ∧
      (∀ i j, Integrable (fun y => ‖Hd y‖*(Y y i*Y y j)) μ) := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun i => z (w i)) n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hi (i : Bool × Option (HullIndex J)) :
      MemLp (fun y => Real.exp s • y) 2 (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i) :=
    memLp_signal_posterior prior s _ _
  have hZ := (coarseTwoStartHull_partition_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2
  exact twoPointNormalizedDensity_weighted_moments
    (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n)
    (coarseTwoStartDensity prior hJ s h Cstar (fun i => z (w i)) n)
    (fun i => (hd i).1) (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.2)
    (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam)
    (sum_twoStartHullWeight _ _) (fun i => (hw i).1)
    (fun y => Real.exp s • y) (measurable_signal s) hi hZ

end SqrtDiffusion.Algorithm.Execution
