import SqrtDiffusion.Algorithm.Execution.CoarseScalarTrace
import SqrtDiffusion.Algorithm.Execution.CoarseVectorTrace
import SqrtDiffusion.Algorithm.Execution.CoarseCovarianceTrace
import SqrtDiffusion.Parameters.CoarseSignedTraceBudget

/-! # Source-budgeted complete real nodal signed trace and next-update transport

The old certified row supplies the absolute nodal data. Actual finite signed
integration then gives the next correction, without positivity of interpolation
weights or an extra posterior certificate. Density remainders remain separate.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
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

/-- Every term of the actual real trace identity is paid from the original source scale. -/
theorem coarseCompleteTrace_nodal (hm : m≤J) (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    |canonicalCoarseTraceData prior hJ s h n (directCoarseNode hJ s h ij) (z w)|≤
      13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  classical
  let t := directCoarseNode hJ s h ij
  let v := Real.exp (t-s)
  let ζ := canonicalCoarseField prior hJ s h n t (z w)
  let Δ := coarsePicardPerturbation prior hJ s h n t (z w)
  let A := v/(v-1)*(jeffreysDiv (Channel.posterior prior s (z w))
    (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w)))).toReal
  let V := (v+1)/(2*v)*‖ζ‖^2-v/(v-1)*⟪Δ,ζ⟫
  let S := -(v-1)/(2*v)*(Channel.operatorTrace (Channel.posteriorCovariance prior t
    (canonicalCoarsePicard prior hJ s h n t (z w)))+v^2*Channel.operatorTrace (Channel.posteriorCovariance prior s (z w)))
  let K := Channel.operatorTrace ((Channel.posteriorCovariance prior t
    (canonicalCoarsePicard prior hJ s h n t (z w))).comp
      (canonicalCoarseJacobian prior hJ s h n t (z w)-ContinuousLinearMap.id ℝ _))
  let R := interpolationRemainderConstant 2*coarseTrajectoryQ J b/h
  have ht : t∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  have hτh : t-s≤h := by have he := (directCoarseNode_mem hJ s p.step_pos ij).2; linarith
  have hA : |A|≤10*R := by
    have ha := (coarseTrajectory_prefix_jeffreys_trace prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn ij.1 ht).2
    convert ha using 1; dsimp [R]; ring
  have hV : |V|≤R :=
    (coarseVectorTrace_nodal prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn ij).2.2.2.trans p.signedTrace_vector_budget
  have hS : |S|≤R := by
    have hs := (coarseScalarTrace_panel prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn ij.1 ht).2
    refine hs.trans (le_trans ?_ p.signedTrace_scalar_covariance_budget)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτh (by norm_num)) p.Dbar_nonneg
  have hK : |K|≤R :=
    (coarseCovarianceTrace_node_le_step prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn ij).trans p.signedTrace_covariance_jacobian_budget
  have he : canonicalCoarseTraceData prior hJ s h n t (z w)=A+V+S-K := by
    dsimp [canonicalCoarseTraceData,A,V,S,K,v,ζ,Δ]
    ring
  change |canonicalCoarseTraceData prior hJ s h n t (z w)|≤_
  rw [he]
  calc
    _ ≤ |A+V+S|+|K| := abs_sub _ _
    _ ≤ (|A+V|+|S|)+|K| := add_le_add (abs_add_le (A+V) S) le_rfl
    _ ≤ ((|A|+|V|)+|S|)+|K| := add_le_add (add_le_add (abs_add_le A V) le_rfl) le_rfl
    _ ≤ ((10*R+R)+R)+R := add_le_add (add_le_add (add_le_add hA hV) hS) hK
    _ = _ := by dsimp [R]; ring

/-- The signed combination uses the genuine derivative at the actual old-row node. -/
theorem coarseCompleteTrace_field (hm : m≤J) (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    let t := directCoarseNode hJ s h ij
    HasFDerivAt (canonicalCoarseField prior hJ s h n t)
      (canonicalCoarseFieldDeriv prior hJ s h n t (z w)) (z w) ∧
    |⟪z w-Channel.posteriorMean prior s (z w),canonicalCoarseField prior hJ s h n t (z w)⟫-
      Channel.operatorTrace (canonicalCoarseFieldDeriv prior hJ s h n t (z w))|≤
      13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  dsimp only
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  refine ⟨hasFDerivAt_canonicalCoarseField prior hJ s h hp n _ (z w),?_⟩
  rw [canonicalCoarseField_signedTrace prior hJ s h hp n _ (directCoarseNode_ne_start hJ s h p.step_pos ij)]
  exact coarseCompleteTrace_nodal prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm n hn ij

/-- Current raw-event address and point identification precede the full nodal bound. -/
theorem coarseCompleteTrace_raw (hm : m<J) (i j : Fin J) :
    let r := coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w
    let e := coarsePicardRawEvent m i j r
    r.2.2[2+2*J+m*coarseRoundAllowance J+i.val*J+j.val]?=some e ∧
    e.1.point=canonicalCoarsePicard prior hJ s h m e.1.time (z w) ∧
    |canonicalCoarseTraceData prior hJ s h m e.1.time (z w)|≤
      13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  dsimp only
  refine ⟨(coarseTrajectory_raw_row prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm i j).1,?_⟩
  have hr := coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hg hm
  rw [coarsePicardRawEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j,
    coarsePicardRawEvent_time prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j]
  exact ⟨rfl,coarseCompleteTrace_nodal prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm.le m le_rfl (i,j)⟩

/-- Finite signed integration transports the old-row bound to the next correction. -/
theorem coarseCompleteTrace_next (hm : m≤J) (n : Fin J) (hn : n.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    |⟪z w-Channel.posteriorMean prior s (z w),coarsePicardPerturbation prior hJ s h (n.val+1) u (z w)⟫-
      Channel.operatorTrace (coarsePicardPerturbationDeriv prior hJ s h (n.val+1) u (z w))|≤
      lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h hp p.step_pos]
  rw [← Real.norm_eq_abs,← directCoarseOp_eq_linOp]
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hR : 0≤13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h := by
    have hC2 := one_le_interpolationRemainderConstant_two
    have hQ := p.Q_pos
    have hh := p.step_pos
    positivity
  change ‖directCoarseNodalIntegral hJ s h
    (fun i j => canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) (z w)) u‖≤_
  have hv (i j : Fin (N+1)) :
      ‖canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) (z w)‖≤
        13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h := by
    simpa only [Real.norm_eq_abs] using
      coarseCompleteTrace_nodal prior hprior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
        p h3 hC heps hepsL hm n.val hn (i,j)
  simpa only [Nat.add_sub_cancel] using directCoarse_nodal_bound_log (E := ℝ) (by omega : 0<N) s p.step_pos
    (fun i j => canonicalCoarseTraceData prior hJ s h n.val (directCoarseNode hJ s h (i,j)) (z w))
    (13*interpolationRemainderConstant 2*coarseTrajectoryQ (N+1) b/h) hR hv u hu

end SqrtDiffusion.Algorithm.Execution
