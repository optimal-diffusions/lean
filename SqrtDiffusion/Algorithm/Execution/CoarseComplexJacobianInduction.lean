import SqrtDiffusion.Algorithm.Execution.CoarseComplexDerivativeBound
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryInduction

/-! # The literal good prefix pays the all-old-row complex Jacobian induction
G_m supplies F_k only for k<=m; those fields supply A_k through k=m+1. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Uniform filled-ellipse deviation, including the next untested mathematical Jacobian. -/
theorem coarseJacobianComplex_prefix_bound (hm : m≤J) :
    ∀ k : ℕ, k≤m+1 → ∀ q : Fin J, ∀ u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25),
      ‖coarseJacobianComplex prior hJ s h (z w) k q u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤10000000*(J:ℝ)*h*L := by
  have hfamilies := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm
  have hcs : ‖clmComplexEuclidean (Channel.posteriorCovariance prior s (z w))‖≤12*L := by
    rw [norm_clmComplexEuclidean,clmFrobeniusSq_posteriorCovariance]
    exact (hfamilies 0 (Nat.zero_le _)).cov_start
  have hL := p.tolerance_pos
  have hh := p.step_pos
  have hj := p.J_real
  have hE (q : Fin J) (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
      ‖coarseEulerJacobianComplex prior s (z w) u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤36*h*L := by
    obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
    have hv1 : ‖Complex.exp (u-(s:ℂ))-1‖≤3*h :=
      (Complex.norm_exp_sub_one_le (by linarith [Real.log_two_lt_d9])).trans (by linarith)
    unfold coarseEulerJacobianComplex
    rw [add_sub_cancel_left,norm_smul]
    exact (mul_le_mul hv1 hcs (norm_nonneg _) (by positivity)).trans_eq (by ring)
  intro k
  induction k with
  | zero =>
    intro _ q u hu
    exact (hE q u hu).trans (by nlinarith [mul_pos hh hL])
  | succ k ih =>
    intro hk q u hu
    have hA (j : Fin J) (v : ℂ) (hv : v∈panelEllipse (directCoarseEndpoint J s h j.castSucc)
        (directCoarseEndpoint J s h j.succ) (26/25)) :
        ‖coarseJacobianComplex prior hJ s h (z w) k j v-
          clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1 :=
      (ih (by omega) j v hv).trans p.complexJacobian_margin
    have hf (j : Fin J) : AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
        (directCoarseEndpoint J s h j.succ) (26/25) (20000*L)
        (coarseFieldDerivativeComplex prior hJ s h Cstar (z w) k j) :=
      analyticOnBernsteinEllipse_coarseFieldDerivativeComplex prior hJ s h Cstar (z w)
        b d1 L p h3 hC k (hfamilies k (by omega)) j (hA j)
    have hnode (j r : Fin J) : coarseFieldDerivativeComplex prior hJ s h Cstar (z w) k j
        (lobattoNode J hJ (directCoarseEndpoint J s h j.castSucc)
          (directCoarseEndpoint J s h j.succ) r : ℂ)=
        coarseDerivativeSamples prior hJ s h (z w) k j r := by
      have ht := lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh j)).le r
      have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh j))
        (by norm_num : (1:ℝ)≤26/25) ht
      have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
        (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) j he
      exact coarseFieldDerivativeComplex_real prior hJ s h Cstar (z w) hh (by linarith) k j ht hς
    have hi := norm_coarseNodalIntegralC_le_of_panel_analytic hJ s hh
      (coarseDerivativeSamples prior hJ s h (z w) k)
      (coarseFieldDerivativeComplex prior hJ s h Cstar (z w) k) q
      (fun j _ => hf j) (fun j _ => hnode j) hu
    obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
    have hi' : ‖coarseNodalIntegralC hJ s h (coarseDerivativeSamples prior hJ s h (z w) k) q u‖≤
        216*(J:ℝ)*(20000*L)*(2*h) := hi.trans
      (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h) (by positivity))
    rw [coarseJacobianComplex]
    calc
      _ = ‖(coarseEulerJacobianComplex prior s (z w) u-clmComplexEuclidean (ContinuousLinearMap.id ℝ _))+
          coarseNodalIntegralC hJ s h (coarseDerivativeSamples prior hJ s h (z w) k) q u‖ := by congr 1; abel
      _ ≤ 36*h*L+216*(J:ℝ)*(20000*L)*(2*h) :=
        (norm_add_le _ _).trans (add_le_add (hE q u hu) hi')
      _ ≤ _ := by nlinarith [mul_pos hh hL]

/-- The bounded holomorphic derivative field is supplied only for the old certified rows. -/
theorem coarseFieldDerivativeComplex_prefix_analytic (hm : m≤J) (k : ℕ) (hk : k≤m) (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) (20000*L)
      (coarseFieldDerivativeComplex prior hJ s h Cstar (z w) k q) :=
  analyticOnBernsteinEllipse_coarseFieldDerivativeComplex prior hJ s h Cstar (z w) b d1 L p h3 hC k
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk)
    q (fun u hu => (coarseJacobianComplex_prefix_bound prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm k (by omega) q u hu).trans p.complexJacobian_margin)

end SqrtDiffusion.Algorithm.Execution
