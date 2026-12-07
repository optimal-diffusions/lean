import SqrtDiffusion.Algorithm.Execution.CoarseTimeJacobian
import SqrtDiffusion.Posterior.OperatorTraceFrobenius

/-! # Actual old-row covariance–Jacobian trace bounds

The covariance is certified only through row m; the Jacobian theorem's extra
next row cannot be substituted here. All physical paired node indices and the
time displacement t−s are retained. No Jeffreys estimate is inferred.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The exact final term of the nodal trace identity has its source-sized causal bound. -/
theorem coarseCovarianceTrace_node (hm : m≤J) (k : ℕ) (hk : k≤m) (a : Fin J × Fin J) :
    |Channel.operatorTrace
      ((Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) (z w))).comp
        (canonicalCoarseJacobian prior hJ s h k (directCoarseNode hJ s h a) (z w) -
          ContinuousLinearMap.id ℝ _))| ≤
      6*lebesgueLog (J-1)*(directCoarseNode hJ s h a-s)*(7584*L)^2 := by
  have hcov := (coarseFrobenius_node_covariance prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk a).2
  have hjac := (coarseTimeJacobian_prefix prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k (by omega)
    (directCoarseNode hJ s h a) (directCoarseNode_mem hJ s p.step_pos a)).2
  have hM : 0≤7584*L := by have := p.tolerance_pos; positivity
  calc
    _ ≤ Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) (z w)))) *
      Real.sqrt (clmFrobeniusSq (canonicalCoarseJacobian prior hJ s h k
        (directCoarseNode hJ s h a) (z w)-ContinuousLinearMap.id ℝ _)) :=
      abs_operatorTrace_comp_le_frobenius _ _
    _ ≤ (7584*L)*(6*lebesgueLog (J-1)*(directCoarseNode hJ s h a-s)*(7584*L)) :=
      mul_le_mul hcov hjac (Real.sqrt_nonneg _) hM
    _ = _ := by ring

/-- The whole-step corollary preserves the same certified-row chronology. -/
theorem coarseCovarianceTrace_node_le_step (hm : m≤J) (k : ℕ) (hk : k≤m)
    (a : Fin J × Fin J) :
    |Channel.operatorTrace
      ((Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) (z w))).comp
        (canonicalCoarseJacobian prior hJ s h k (directCoarseNode hJ s h a) (z w) -
          ContinuousLinearMap.id ℝ _))| ≤ 6*lebesgueLog (J-1)*h*(7584*L)^2 := by
  refine (coarseCovarianceTrace_node prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm k hk a).trans ?_
  have ht := (directCoarseNode_mem hJ s p.step_pos a).2
  have hΛ := lebesgueLog_nonneg (J-1)
  gcongr
  linarith

end SqrtDiffusion.Algorithm.Execution
