import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget

/-! # Pairwise bounds for the actual combined old-row family -/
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

theorem coarseTwoStart_pair_hellinger (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    squaredHellinger (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i)
      (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n j)≤25/b := by
  have hcol := coarseAuxiliary_collision_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs (w false) (w true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hθsq : θ^2≤1 := by nlinarith [hθ.1,hθ.2]
  have hcol' : squaredHellinger (Channel.posterior prior s (z (w false)))
      (Channel.posterior prior s (z (w true)))≤1/b := by
    calc _ ≤ θ^2/(3*b^2) := hcol.1.trans hcol.2.1
         _ ≤ 1/(3*b^2) := div_le_div_of_nonneg_right hθsq (by positivity)
         _ ≤ 1/b := div_le_div_of_nonneg_left (by norm_num) p.b_pos (by nlinarith [p.large])
  have hstart (i j : Bool) : squaredHellinger (Channel.posterior prior s (z (w i)))
      (Channel.posterior prior s (z (w j)))≤1/b := by
    cases i <;> cases j
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
    · exact hcol'
    · simpa only [squaredHellinger_comm] using hcol'
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
  have hown (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs (w i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have ht := sqrt_squaredHellinger_le_two_own_start
    (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i)
    (Channel.posterior prior s (z (w i.1)))
    (Channel.posterior prior s (z (w j.1)))
    (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n j)
    (hown i) (hown j) (hstart i.1 j.1)
  have hs : Real.sqrt (4/b)=2*Real.sqrt (1/b) := by
    rw [show (4:ℝ)/b=4*(1/b) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    rw [show Real.sqrt (4:ℝ)=2 by
      convert Real.sqrt_sq (by norm_num : (0:ℝ)≤2) using 1; norm_num]
  rw [hs] at ht
  have hh : Real.sqrt (squaredHellinger (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i)
      (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n j))≤5*Real.sqrt (1/b) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (squaredHellinger_nonneg _ _),mul_pow,
    Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)] at hsq
  convert hsq using 1; ring

theorem coarseTwoStart_pair_mean (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i)-
      (∫ y, Real.exp s • y ∂coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n j)‖≤Real.sqrt (12*L) := by
  have hc (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_signal_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs (w i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hi (i : Bool × Option (HullIndex J)) :
      MemLp (fun y => Real.exp s • y) 2 (coarseTwoStartLaw prior hJ s h Cstar (fun i => z (w i)) n i) :=
    memLp_signal_posterior prior s _ _
  have hh := (coarseTwoStart_pair_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn j i).trans p.two_start_pairwise_mean_budget
  have hL : 0≤12*L := mul_nonneg (by norm_num) p.tolerance_pos.le
  have hb := norm_mean_sub_sq_le_hellinger_frobenius (fun y => Real.exp s • y)
    (hi j) (hi i) hL (hc j) (hc i) (hh.trans (by norm_num))
  apply Real.le_sqrt_of_sq_le
  have hhL := mul_le_mul_of_nonneg_right hh hL
  nlinarith

end SqrtDiffusion.Algorithm.Execution
