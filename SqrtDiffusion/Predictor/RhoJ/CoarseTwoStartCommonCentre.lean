import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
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
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCommonCentre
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

omit hk0 hθ hcollision in
/-- The combined moment bound depends on the derived geometry package. -/
theorem coarseTwoStart_common_exp_of_control
    (hctrl : CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar)
      (z false) (z true)) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    Integrable (fun y => Real.exp ((1/80)*channelExpMomentStatistic prior s (z false) y))
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) ∧
    (∫ y, Real.exp ((1/80)*channelExpMomentStatistic prior s (z false) y)
      ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)≤
      Real.exp (96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2) := by
  have hf := coarseHullVertex_moment_inputs cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have h0 := coarseHullVertex_moment_inputs cρ prior hJ s h Cstar eps L b d1 (z false) m (hg false) p h3 hC heps hepsL hm n hn none
  have hH := coarseTwoStart_pair_hellinger_of_initial cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm hctrl.initial_hellinger n hn (false,none) i
  have hd := coarseTwoStart_cross_displacement_of_control cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm hctrl n hn i
  have hb := common_exp_moment_of_hellinger prior (z false)
    (coarseHullVertex cρ prior hJ s h Cstar (z i.1) n i.2).2 hf.1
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

/-- Genuine integrability at the first starting center for every actual combined vertex. -/
theorem coarseTwoStart_common_exp (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    Integrable (fun y => Real.exp ((1/80)*channelExpMomentStatistic prior s (z false) y))
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) ∧
    (∫ y, Real.exp ((1/80)*channelExpMomentStatistic prior s (z false) y)
      ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)≤
      Real.exp (96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2) := by
  exact coarseTwoStart_common_exp_of_control cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm
    (coarseTwoStart_control_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp) n hn i

omit hk0 hθ hcollision in
/-- Residual differences are controlled by the initial geometry and covariance. -/
theorem coarseTwoStart_residual_difference_sq_of_control
    (hctrl : CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar)
      (z false) (z true)) :
    ‖(z true-Channel.posteriorMean prior s (z true))-
      (z false-Channel.posteriorMean prior s (z false))‖^2≤
      8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b := by
  have hl' := hctrl.starting_distance
  have hH := hctrl.initial_hellinger
  have hsmall : 1/b≤1/2 :=
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤25) p.b_pos.le).trans
      (p.two_start_pairwise_mean_budget.trans (by norm_num))
  have hf (j : Bool) := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 (z j) m (hg j) p h3 heps hepsL
  have hm := norm_sq_testedMeanOffset_le_hellinger prior (z false) (z true) le_rfl hsmall
    (by have := p.tolerance_pos; positivity : 0≤12*L) (hf false).1 (hf true).1 hH
  have hm' : ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖^2≤96*L/b := by
    simpa only [testedMeanOffset,sub_self,Real.exp_zero,one_smul] using hm.trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl' 2
  have he : (z true-Channel.posteriorMean prior s (z true))-
      (z false-Channel.posteriorMean prior s (z false))=
      (z true-z false)-
        (Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)) := by abel
  rw [he]
  have ht := norm_sub_le (z true-z false)
    (Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false))
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hm'' : ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖^2≤96*(L/b) := by
    convert hm' using 1;ring
  calc _ ≤ 8*(coarseTrajectoryDelta J b h L Cstar)^2+192*(L/b) := by
         nlinarith only [ht2,hm'',hsq,sq_nonneg (‖z true-z false‖-
           ‖Channel.posteriorMean prior s (z true)-Channel.posteriorMean prior s (z false)‖)]
       _ = _ := by ring

/-- The two starting residuals are close at the original inverse-scale covariance budget. -/
theorem coarseTwoStart_residual_difference_sq (hp : MemLp id 2 prior) :
    ‖(z true-Channel.posteriorMean prior s (z true))-
      (z false-Channel.posteriorMean prior s (z false))‖^2≤
      8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b := by
  exact coarseTwoStart_residual_difference_sq_of_control cρ prior hJ s h Cstar eps L b d1 z m hg p
    h3 hC heps hepsL hm
    (coarseTwoStart_control_of_collision cρ prior hJ s h Cstar eps L b d1 z m hg p
      h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp)


end SqrtDiffusion.RhoJ
