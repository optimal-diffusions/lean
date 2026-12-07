import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowFamily
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Two actual old rows share the original posterior family budget

The two finite families retain duplicate vertices and use the sharper per-vertex
KL bound, rather than doubling the coarse family budget. No chord or contraction
conclusion is assumed or proved here.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The Boolean selects an actual row at the same original starting point. -/
def coarseTwoRowPoint (hJ : 2≤J) (s h Cstar : ℝ) (x : EuclideanSpace ℝ ι)
    (rows : Bool → ℕ) (i : Bool × HullIndex J) : EuclideanSpace ℝ ι :=
  hullAuxPoint prior J s h Cstar (rhoJ cρ J) x
    (coarsePriorCoefficient prior hJ s h x (rows i.1)) i.2

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Row zero is the Euler family; a positive row uses only its previous completed block. -/
theorem coarseTrajectory_prior_vertex_kl_le (hm : m≤J) (n : ℕ) (hn : n≤m)
    (a : HullIndex J) :
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z n) a))≤ENNReal.ofReal (4/b) := by
  cases n with
  | zero =>
    have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 heps hepsL
    have hb : (2:ℝ)/b≤4/b := div_le_div_of_nonneg_right (by norm_num) p.b_pos.le
    have hk := hp.2.2.2
    simpa only [coarsePriorCoefficient,hullAuxPoint_zero] using
      hk.trans (ENNReal.ofReal_le_ofReal hb)
  | succ n =>
    let k : Fin J := ⟨n,by omega⟩
    have hk := (coarseTrajectory_prefix_slot_certificates cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm k (by dsimp [k]; omega) a).2.2.2
    have he : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarsePriorCoefficient prior hJ s h z (n+1)) a =
        coarsePotentialPoint cρ hJ prior s h Cstar z (k,a) := by
      rw [coarsePotentialPoint_source, ←coarsePicardCoefficient_eq_potential prior hJ s h z k]
      rfl
    rw [he]
    exact hk

/-- Two rows cost at most 16J²/b, fitting the already paid 16J³/b budget. -/
theorem coarseTrajectory_twoRow_kl_sum_le (hm : m≤J) (rows : Bool → ℕ)
    (hrows : ∀ side,rows side≤m) :
    (∑ i : Bool × HullIndex J,klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTwoRowPoint cρ prior hJ s h Cstar z rows i)))≤
      ENNReal.ofReal (coarseTrajectoryQ J b) := by
  have hvertex (i : Bool × HullIndex J) := coarseTrajectory_prior_vertex_kl_le cρ prior hJ s h Cstar
    eps L b d1 z m hg p h3 hC heps hepsL hm (rows i.1) (hrows i.1) i.2
  have hsum : (∑ i : Bool × HullIndex J,klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTwoRowPoint cρ prior hJ s h Cstar z rows i)))≤
      ENNReal.ofReal (16*(J:ℝ)^2/b) := by
    calc _ ≤ ∑ _i : Bool × HullIndex J,ENNReal.ofReal (4/b) :=
            Finset.sum_le_sum (fun i _ => hvertex i)
         _ = ENNReal.ofReal (∑ _i : Bool × HullIndex J,(4/b:ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (by norm_num) p.b_pos.le)).symm
         _ = _ := by
           congr 1
           simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
             Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
           ring
  apply hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold coarseTrajectoryQ
  apply div_le_div_of_nonneg_right _ p.b_pos.le
  have hj := p.J_real
  nlinarith [sq_nonneg (J:ℝ),mul_nonneg (sq_nonneg (J:ℝ)) (by linarith : (0:ℝ)≤(J:ℝ)-1)]

/-- All original scalar guards and the common-centre moment budget remain unchanged. -/
theorem coarseTrajectory_twoRow_family (hm : m≤J) (rows : Bool → ℕ)
    (hrows : ∀ side,rows side≤m) :
    PositiveTrajectoryTested prior s z
      (fun _ : Bool × HullIndex J => s+3*h)
      (coarseTwoRowPoint cρ prior hJ s h Cstar z rows)
      (12*L) (16*d1) (coarseTrajectoryQ J b)
      (coarseTrajectoryDelta J b h L Cstar) := by
  have hf (side : Bool) := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm (rows side) (hrows side)
  refine { scale_pos := (hf false).scale_pos
           one_le_D := (hf false).one_le_D
           Q_nonneg := (hf false).Q_nonneg
           Q_small := (hf false).Q_small
           delta_nonneg := (hf false).delta_nonneg
           time_ge := fun i => (hf i.1).time_ge i.2
           cov_start := (hf false).cov_start
           cov_tested := fun i => (hf i.1).cov_tested i.2
           exp_start := (hf false).exp_start
           exp_tested := fun i => (hf i.1).exp_tested i.2
           scale := fun i => (hf i.1).scale i.2
           disp := fun i => (hf i.1).disp i.2
           kl := coarseTrajectory_twoRow_kl_sum_le cρ prior hJ s h Cstar eps L b d1 z m
             hg p h3 hC heps hepsL hm rows hrows }

end SqrtDiffusion.RhoStar
