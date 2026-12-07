import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCrossDisplacement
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

/-- Genuine integrability at the first starting center for every actual combined vertex. -/
theorem coarseTwoStart_common_exp (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    Integrable (fun y => Real.exp ((1/80)*channelExpMomentStatistic prior s (z (w false)) y))
      (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i) ∧
    (∫ y, Real.exp ((1/80)*channelExpMomentStatistic prior s (z (w false)) y)
      ∂coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)≤
      Real.exp (96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2) := by
  have hf := coarseHullVertex_moment_inputs prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have h0 := coarseHullVertex_moment_inputs prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) m (hg false) p h3 hC heps hepsL hm n hn none
  have hH := coarseTwoStart_pair_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn (false,none) i
  have hd := coarseTwoStart_cross_displacement prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn i
  have hb := common_exp_moment_of_hellinger prior (z (w false))
    (coarseHullVertex prior hJ s h Cstar (z (w i.1)) n i.2).2 hf.1
    (by have := p.b_pos; positivity : 0≤25/b)
    (p.two_start_pairwise_mean_budget.trans (by norm_num))
    (by have := p.tolerance_pos; positivity : 0≤12*L)
    h0.2.2.1 hf.2.2.1 hH (by linarith [p.intrinsic] : 1≤16*d1)
    (mul_nonneg (by norm_num : (0:ℝ)≤3) p.delta_nonneg)
    h0.2.2.2.1 hf.2.2.2.1 hf.2.1 hd
  have he : 6*(16*d1)+(25/b)*(12*L)+(3*coarseTrajectoryDelta J b h L Cstar)^2=
      96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2 := by ring
  rw [he] at hb
  exact hb

/-- The two starting residuals are close at the original inverse-scale covariance budget. -/
theorem coarseTwoStart_residual_difference_sq (hp : MemLp id 2 prior) :
    ‖(z (w true)-Channel.posteriorMean prior s (z (w true)))-
      (z (w false)-Channel.posteriorMean prior s (z (w false)))‖^2≤
      8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b := by
  have hl := (coarseAuxiliary_collision_localization prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) (w true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp).1
  have hl' : ‖z (w true)-z (w false)‖≤2*coarseTrajectoryDelta J b h L Cstar := by
    have hmul := mul_le_mul_of_nonneg_right hθ.2 p.delta_nonneg
    linarith
  have hH0 := coarseAuxiliary_collision_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w false) (w true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hθsq : θ^2≤1 := by nlinarith [hθ.1,hθ.2]
  have hH : squaredHellinger (Channel.posterior prior s (z (w false)))
      (Channel.posterior prior s (z (w true)))≤1/b :=
    (hH0.1.trans hH0.2.1).trans ((div_le_div_of_nonneg_right hθsq
      (by have := p.b_pos; positivity)).trans p.two_start_collision_budget)
  have hsmall : 1/b≤1/2 :=
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤25) p.b_pos.le).trans
      (p.two_start_pairwise_mean_budget.trans (by norm_num))
  have hf (j : Bool) := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w j) m (hg j) p h3 heps hepsL
  have hm := norm_sq_testedMeanOffset_le_hellinger prior (z (w false)) (z (w true)) le_rfl hsmall
    (by have := p.tolerance_pos; positivity : 0≤12*L) (hf false).1 (hf true).1 hH
  have hm' : ‖Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))‖^2≤96*L/b := by
    simpa only [testedMeanOffset,sub_self,Real.exp_zero,one_smul] using hm.trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl' 2
  have he : (z (w true)-Channel.posteriorMean prior s (z (w true)))-
      (z (w false)-Channel.posteriorMean prior s (z (w false)))=
      (z (w true)-z (w false))-
        (Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))) := by abel
  rw [he]
  have ht := norm_sub_le (z (w true)-z (w false))
    (Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false)))
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hm'' : ‖Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))‖^2≤96*(L/b) := by
    convert hm' using 1;ring
  calc _ ≤ 8*(coarseTrajectoryDelta J b h L Cstar)^2+192*(L/b) := by
         nlinarith only [ht2,hm'',hsq,sq_nonneg (‖z (w true)-z (w false)‖-
           ‖Channel.posteriorMean prior s (z (w true))-Channel.posteriorMean prior s (z (w false))‖)]
       _ = _ := by ring


end SqrtDiffusion.Algorithm.Execution
