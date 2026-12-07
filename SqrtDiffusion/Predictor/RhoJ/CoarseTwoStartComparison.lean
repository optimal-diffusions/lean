import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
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
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision

/-- The historical collision route supplies the initial Hellinger fact separately. -/
theorem coarseTwoStart_initial_hellinger_of_collision :
    squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true)) ≤ 1/b := by
  have hcol := coarseAuxiliary_collision_hellinger cρ prior hJ s h Cstar eps L b d1 (z false) (z true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hθsq : θ^2≤1 := by nlinarith [hθ.1,hθ.2]
  have hbound : squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true))≤1/b := by
    calc _ ≤ θ^2/(3*b^2) := hcol.1.trans hcol.2.1
         _ ≤ 1/(3*b^2) := div_le_div_of_nonneg_right hθsq (by positivity)
         _ ≤ 1/b := div_le_div_of_nonneg_left (by norm_num) p.b_pos (by nlinarith [p.large])
  exact hbound

omit hk0 hθ hcollision in
/-- Pairwise control needs only initial Hellinger proximity, independently of its origin. -/
theorem coarseTwoStart_pair_hellinger_of_initial
    (hstart01 : squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true)) ≤ 1/b) (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    squaredHellinger (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n j)≤25/b := by
  have hstart (i j : Bool) : squaredHellinger (Channel.posterior prior s (z i))
      (Channel.posterior prior s (z j))≤1/b := by
    cases i <;> cases j
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
    · exact hstart01
    · simpa only [squaredHellinger_comm] using hstart01
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
  have hown (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_hellinger cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have ht := sqrt_squaredHellinger_le_two_own_start
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (Channel.posterior prior s (z i.1))
    (Channel.posterior prior s (z j.1))
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n j)
    (hown i) (hown j) (hstart i.1 j.1)
  have hs : Real.sqrt (4/b)=2*Real.sqrt (1/b) := by
    rw [show (4:ℝ)/b=4*(1/b) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    rw [show Real.sqrt (4:ℝ)=2 by
      convert Real.sqrt_sq (by norm_num : (0:ℝ)≤2) using 1; norm_num]
  rw [hs] at ht
  have hh : Real.sqrt (squaredHellinger (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n j))≤5*Real.sqrt (1/b) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (squaredHellinger_nonneg _ _),mul_pow,
    Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)] at hsq
  convert hsq using 1; ring

theorem coarseTwoStart_pair_hellinger (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    squaredHellinger (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n j)≤25/b := by
  exact coarseTwoStart_pair_hellinger_of_initial cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm
    (coarseTwoStart_initial_hellinger_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision) n hn i j

omit hk0 hθ hcollision in
/-- Mean comparison for the combined family from initial Hellinger proximity. -/
theorem coarseTwoStart_pair_mean_of_initial
    (hstart01 : squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true)) ≤ 1/b) (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)-
      (∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n j)‖≤Real.sqrt (12*L) := by
  have hc (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_signal_covariance cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hi (i : Bool × Option (HullIndex J)) :
      MemLp (fun y => Real.exp s • y) 2 (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_signal_posterior prior s _ _
  have hh := (coarseTwoStart_pair_hellinger_of_initial cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm hstart01 n hn j i).trans p.two_start_pairwise_mean_budget
  have hL : 0≤12*L := mul_nonneg (by norm_num) p.tolerance_pos.le
  have hb := norm_mean_sub_sq_le_hellinger_frobenius (fun y => Real.exp s • y)
    (hi j) (hi i) hL (hc j) (hc i) (hh.trans (by norm_num))
  apply Real.le_sqrt_of_sq_le
  have hhL := mul_le_mul_of_nonneg_right hh hL
  nlinarith

theorem coarseTwoStart_pair_mean (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)-
      (∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n j)‖≤Real.sqrt (12*L) := by
  exact coarseTwoStart_pair_mean_of_initial cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm
    (coarseTwoStart_initial_hellinger_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision) n hn i j

end SqrtDiffusion.RhoJ
