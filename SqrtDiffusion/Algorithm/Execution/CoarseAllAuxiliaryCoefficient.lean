import SqrtDiffusion.Algorithm.Execution.CoarseComplexJacobianInduction

/-! # Original derivative DCT coefficients for every old certified row
The panel-local holomorphic supplier is derived from G_m; no decay callback is assumed. -/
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

/-- Scaled derivative coefficients of every actual old row have no ambient-dimension loss. -/
theorem coarseAuxiliaryCoefficientDerivative_prefix (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (q r : Fin J) :
    (26/25:ℝ)^r.val*Real.sqrt (clmFrobeniusSq
      (coarsePotentialCoefficientDeriv prior hJ s h k0 (z w) q r))≤1080000*L := by
  obtain ⟨N,rfl⟩ : ∃ N, J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)
  have hf := coarseFieldDerivativeComplex_prefix_analytic prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0.val hk0 q
  have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ)
      (coarseFieldDerivativeComplex prior hJ s h Cstar (z w) k0.val q)=
      fun j => clmComplexEuclidean (coarsePotentialValuesDeriv prior hJ s h k0 (z w) q j) := by
    funext j
    unfold lobattoNodalData
    have hu := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q))
      (by norm_num : (1:ℝ)≤26/25) (lobattoNode_mem hJ _ _ hab.le j)
    have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
    rw [coarseFieldDerivativeComplex_real prior hJ s h Cstar (z w) p.step_pos (by linarith)
      k0.val q (lobattoNode_mem hJ _ _ hab.le j) hς]
    rfl
  have hb := rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab
    (by norm_num : (1.04:ℝ)≤26/25) hf r
  rw [hd] at hb
  have hm := map_lobattoChebyshevCoefficient clmComplexEuclidean
    (fun j => coarsePotentialValuesDeriv prior hJ s h k0 (z w) q j) r
  rw [← hm,norm_clmComplexEuclidean] at hb
  change (26/25:ℝ)^r.val*Real.sqrt (clmFrobeniusSq
    (lobattoChebyshevCoefficient N (fun j => coarsePotentialValuesDeriv prior hJ s h k0 (z w) q j) r))≤_
  convert hb using 1
  ring

end SqrtDiffusion.Algorithm.Execution
