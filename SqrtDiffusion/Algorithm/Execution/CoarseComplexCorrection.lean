import SqrtDiffusion.Predictor.ComplexNodalBasis
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryInduction
import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace

/-! # The actual old-row complex correction, with exact hull identification -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior Parameters
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

def coarseFieldSamplesComplex (k : ℕ) (i j : Fin J) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification (canonicalCoarseField prior hJ s h k (directCoarseNode hJ s h (i,j)) z)

def coarseCorrectionComplex : ℕ → Fin J → ℂ → EuclideanSpace ℂ ι
  | 0,_,_ => 0
  | k+1,q,u => coarseNodalIntegralC hJ s h (coarseFieldSamplesComplex prior hJ s h z k) q u

theorem coarseCorrectionComplex_eq_hull (hh : 0<h) (k : ℕ) (q : Fin J) (u : ℂ) :
    coarseCorrectionComplex prior hJ s h z k q u=
      hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h z k) u := by
  cases k with
  | zero => simp [coarseCorrectionComplex,coarsePriorCoefficient,hullDisplacement]
  | succ k =>
    obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
    unfold coarseCorrectionComplex coarseNodalIntegralC
    simp only [Fin.cast_eq_self]
    rw [directCoarseNodalIntegralC_eq_sum_basis (by omega : 0<N) s hh]
    unfold hullDisplacement coarsePriorCoefficient
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    unfold coarseFieldSamplesComplex coarsePicardCoefficient coarseCoefficient
    simp only [Nat.add_sub_cancel,Fin.cast_eq_self,lobattoChebyshevCoefficient,map_smul,map_sum]
    rfl

theorem differentiable_coarseCorrectionComplex (k : ℕ) (q : Fin J) :
    Differentiable ℂ (coarseCorrectionComplex prior hJ s h z k q) := by
  cases k with
  | zero => exact differentiable_const _
  | succ k => exact differentiable_coarseNodalIntegralC hJ s h _ q

theorem coarseCorrectionComplex_real (hh : 0<h) (k : ℕ) (q : Fin J) {t : ℝ}
    (ht : t∈directCoarsePanel J s h q) :
    coarseCorrectionComplex prior hJ s h z k q (t:ℂ)=
      realEuclideanComplexification (coarsePicardPerturbation prior hJ s h k t z) := by
  rw [coarseCorrectionComplex_eq_hull prior hJ s h z hh k q,hullDisplacement_real]
  congr 1
  have he := canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q ht
  unfold coarseHullCurve at he
  unfold coarsePicardPerturbation
  rw [he]
  change _ = (eulerMap prior s (t-s) z+_)-eulerMap prior s (t-s) z
  abel

theorem coarseHullField_node_eq_samples (Cstar : ℝ) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (k : ℕ) (q r : Fin J) :
    coarseHullField prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q
      (lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc)
        (directCoarseEndpoint J s h q.succ) r : ℂ)=
      coarseFieldSamplesComplex prior hJ s h z k q r := by
  let t := lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) r
  have ht : t∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh q)).le r
  have he := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q))
    (by norm_num : (1:ℝ)≤26/25) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q he
  rw [coarseHullField_real prior J s h z (coarsePriorCoefficient prior hJ s h z k) q Cstar
    (by omega) hh (by linarith) t hς]
  unfold coarseFieldSamplesComplex
  congr 1
  unfold directCenteredField
  rw [← canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q ht]
  rfl

variable {H : Type*} (Cstar eps L b d1 : ℝ)
variable (zHist : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι) (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (zHist w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) zHist g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual preceding row supplies the distance factor, before current auxiliary tests. -/
theorem coarseCorrectionComplex_prefix_bound (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarseCorrectionComplex prior hJ s h (zHist w) k q u‖≤
      216*(J:ℝ)*coarseTrajectoryFieldBound J b L*‖u-(s:ℂ)‖ := by
  cases k with
  | zero =>
    change ‖(0 : EuclideanSpace ℂ ι)‖≤_
    rw [norm_zero]
    unfold coarseTrajectoryFieldBound
    positivity
  | succ k =>
    exact norm_coarseNodalIntegralC_le_of_panel_analytic hJ s p.step_pos
      (coarseFieldSamplesComplex prior hJ s h (zHist w) k)
      (fun j => coarseHullField prior J s h Cstar (zHist w)
        (coarsePriorCoefficient prior hJ s h (zHist w) k) j) q
      (fun j _ => coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1
        zHist g0 g1 gs w m hg p h3 hC heps hepsL hm k (by omega) j)
      (fun j _ r => coarseHullField_node_eq_samples prior hJ s h (zHist w) Cstar p.step_pos h3 hC k j r) hu

end SqrtDiffusion.Algorithm.Execution
