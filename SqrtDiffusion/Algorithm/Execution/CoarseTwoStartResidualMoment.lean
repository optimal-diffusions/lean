import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCommonCentre
import SqrtDiffusion.Posterior.ConvexResidualMoment
import SqrtDiffusion.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
/-- The literal convex combination of the two starting denoising residuals. -/
def coarseTwoStartResidual (s : ℝ) (x : Bool → EuclideanSpace ℝ ι) (lam : ℝ) : EuclideanSpace ℝ ι :=
  (1-lam) • (x false-Channel.posteriorMean prior s (x false))+
    lam • (x true-Channel.posteriorMean prior s (x true))

/-- Common center is always the first actual starting posterior mean. -/
def coarseTwoStartStatistic (s : ℝ) (x : Bool → EuclideanSpace ℝ ι) (lam : ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  eulerTiltStatistic (coarseTwoStartResidual prior s x lam)
    (Channel.posteriorFluctuation prior s (x false) y)

theorem measurable_coarseTwoStartStatistic (s : ℝ) (x : Bool → EuclideanSpace ℝ ι) (lam : ℝ) :
    Measurable (coarseTwoStartStatistic prior s x lam) :=
  measurable_eulerTiltStatistic _ (measurable_posteriorFluctuation (prior := prior) s (x false))

theorem coarseTwoStartStatistic_nonneg (s : ℝ) (x : Bool → EuclideanSpace ℝ ι) (lam : ℝ)
    (y : EuclideanSpace ℝ ι) : 0≤coarseTwoStartStatistic prior s x lam y :=
  eulerTiltStatistic_nonneg _ _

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

/-- The combined actual family has the common-center moment required by its Euler-offset tilt. -/
theorem coarseTwoStart_convex_residual_moment (hp : MemLp id 2 prior) (n : ℕ) (hn : n≤m)
    (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) (i : Bool × Option (HullIndex J)) :
    Integrable (fun y => Real.exp ((1/160)*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y))
      (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i) ∧
    (∫ y, Real.exp ((1/160)*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y)
      ∂coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)≤
      Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hc := coarseTwoStart_common_exp prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn i
  have hr := coarseTwoStart_residual_difference_sq prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp
  have hb := common_exp_moment_convex_residual
    (Channel.posteriorFluctuation prior s (z (w false)))
    (measurable_posteriorFluctuation (prior := prior) s (z (w false)))
    (z (w false)-Channel.posteriorMean prior s (z (w false)))
    (z (w true)-Channel.posteriorMean prior s (z (w true))) hlam hr hc.1 hc.2
  exact ⟨hb.1,hb.2.trans (Real.exp_le_exp.mpr p.two_start_common_budget)⟩

end SqrtDiffusion.Algorithm.Execution
