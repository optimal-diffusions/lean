import SqrtDiffusion.Algorithm.Execution.CoarseCompleteTrace
import SqrtDiffusion.Algorithm.Execution.CoarseSignedDensity
import SqrtDiffusion.Parameters.CoarseDensityRemainderBudget

/-! # Actual quadratic density remainder under the original good prefix

The four physical terms retain the causal square before source margins pay them.
Finite prior moment supplies genuine differentiation, while the effective base
trace comes from the normalized posterior exponential moment.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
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

/-- Genuine physical covariance, displacement and derivative control retains (u−s)². -/
theorem coarseDensityRemainder_time (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0≤coarseDensityRemainder prior hJ s h n u (z w) ∧
    coarseDensityRemainder prior hJ s h n u (z w)≤
      4*(u-s)^2*(80*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
        (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
        ((10/3)*lebesgueLog (J-1)*(7584*L))^2) := by
  let q : Fin J := ⟨0,by omega⟩
  have ht : directCoarseNode hJ s h (q,q)∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)).le q
  have htrace := (coarseScalarTrace_traces prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm 0 (Nat.zero_le _) q ht).1.2
  have hcov := (coarseFrobenius_start_covariance prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 heps hepsL).2
  rw [clmFrobeniusSq_posteriorCovariance] at hcov
  have hc := (Real.sqrt_le_iff).1 hcov |>.2
  have hdisp : ‖coarsePicardPerturbation prior hJ s h n u (z w)‖≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(u-s) :=
    coarseInjectivity_causal_displacement prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n (hn.trans (min_le_left _ _)) hu
  have hd := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
  have hj := (coarseTimePerturbationJacobian_prefix prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn u hu).2
  have hj' := (Real.sqrt_le_iff).1 hj |>.2
  refine ⟨coarseDensityRemainder_nonneg prior hJ s h n u (z w),?_⟩
  unfold coarseDensityRemainder
  rw [trace_channelCovMat]
  calc
    _ ≤ 4*((u-s)^2*(80*coarseTrajectoryDbar J b d1 h L Cstar)+
        (u-s)^2*(7584*L)^2+
        (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(u-s))^2+
        ((10/3)*lebesgueLog (J-1)*(u-s)*(7584*L))^2) := by gcongr
    _ = _ := by ring

/-- All four actual quadratic terms are paid without strengthening the source scale. -/
theorem coarseDensityRemainder_le_one (hm : m≤J) (n : ℕ) (hn : n≤min (m+1) J)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    coarseDensityRemainder prior hJ s h n u (z w)≤1 :=
  (coarseDensityRemainder_time prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm n hn u hu).2.trans
    (p.densityRemainder_time_budget (by linarith) (by linarith [hu.1]) (by linarith [hu.2]))

end SqrtDiffusion.Algorithm.Execution
