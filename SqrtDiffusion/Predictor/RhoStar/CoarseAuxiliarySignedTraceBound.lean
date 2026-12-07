import SqrtDiffusion.Algorithm.Execution.CoarseComplexTraceBudget
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliarySignedTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceBound
import SqrtDiffusion.Predictor.RhoStar.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceData
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual endpoint-weighted DCT signed traces, including every auxiliary segment -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters
open scoped RealInnerProductSpace
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Literal DCT-I modes, including both endpoint weights, of the actual old-row trace. -/
theorem coarseTraceCoefficient_prefix_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q r : Fin J) :
    (rhoJ cρ J)^r.val*abs (lobattoChebyshevCoefficient (J-1)
      (fun j => canonicalCoarseTraceData prior hJ s h n (coarseNode hJ s h q (Fin.cast (by omega) j)) z)
      (Fin.cast (by omega) r))≤54*coarseTraceBudget J b d1 h L Cstar := by
  obtain ⟨N,rfl⟩ : ∃ N,J=N+1 := ⟨J-1,by omega⟩
  have hN : 0<N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s p.step_pos q)
  have hf := coarseComplexTraceData_prefix_analytic cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q
  have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ)
      (coarseComplexTraceData cρ prior hJ s h Cstar z n q)=
      fun j => (canonicalCoarseTraceData prior hJ s h n (coarseNode hJ s h q j) z:ℂ) := by
    funext j
    unfold lobattoNodalData
    exact coarseComplexTraceData_real cρ prior hJ s h Cstar z n q p.step_pos h3 (by linarith)
      (lobattoNode_mem hJ _ _ hab.le j)
  have hb := rhoJ_coeff_54 cρ hN hab hf r
  rw [hd] at hb
  have hm := map_lobattoChebyshevCoefficient Complex.ofRealCLM.toLinearMap
    (fun j => canonicalCoarseTraceData prior hJ s h n (coarseNode hJ s h q j) z) r
  simp only [ContinuousLinearMap.coe_coe,Complex.ofRealCLM_apply] at hm
  rw [← hm,Complex.norm_real,Real.norm_eq_abs] at hb
  convert hb using 1
  simp [lobattoChebyshevCoefficient]

/-- The literal source auxiliary scale cancels rho^r once, for either sign. -/
theorem coarseAuxiliary_scaled_signedTrace_bound (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) :
    abs ((hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^a.1.2.val))*
      lobattoChebyshevCoefficient (J-1)
        (fun j => canonicalCoarseTraceData prior hJ s h k.val
          (coarseNode hJ s h a.1.1 (Fin.cast (by omega) j)) z) (Fin.cast (by omega) a.1.2))≤1/2 := by
  have hb := coarseTraceCoefficient_prefix_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k.val hk a.1.1 a.1.2
  have hs : abs (hullAuxSign a.2)=1 := by cases a.2 <;> norm_num [hullAuxSign]
  rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (by have := p.step_pos; positivity)]
  calc _ = (Cstar*h*(J:ℝ)^2)*((rhoJ cρ J)^a.1.2.val*abs (lobattoChebyshevCoefficient (J-1)
        (fun j => canonicalCoarseTraceData prior hJ s h k.val
          (coarseNode hJ s h a.1.1 (Fin.cast (by omega) j)) z) (Fin.cast (by omega) a.1.2))) := by ring
       _ ≤ (Cstar*h*(J:ℝ)^2)*(54*coarseTraceBudget J b d1 h L Cstar) :=
         mul_le_mul_of_nonneg_left hb (by have := p.step_pos; positivity)
       _ ≤ 1/2 := by
         have ha := CoarseTrajectoryScale.signed_trace_allowance p hC
         nlinarith

variable (hp : MemLp id 2 prior)
include hp

/-- Every real segment parameter is retained; no endpoint-to-segment density inference. -/
theorem coarseAuxSegmentPerturbation_signedTrace_abs_le (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) (θ : ℝ) :
    abs (⟪z-Channel.posteriorMean prior s z,θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z⟫-
      Channel.operatorTrace (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))≤abs θ/2 := by
  rw [coarseAuxSegmentPerturbation_signedTrace cρ prior hJ s h Cstar hp p.step_pos,abs_mul]
  have hb := coarseAuxiliary_scaled_signedTrace_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg θ)).trans_eq (by ring)

/-- The whole closed Euler-to-auxiliary segment has the same half allowance. -/
theorem coarseAuxSegmentPerturbation_signedTrace_abs_le_half (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    abs (⟪z-Channel.posteriorMean prior s z,θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z⟫-
      Channel.operatorTrace (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))≤1/2 := by
  have hb := coarseAuxSegmentPerturbation_signedTrace_abs_le cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hp hm k hk a θ
  rw [abs_of_nonneg hθ.1] at hb
  linarith [hθ.2]

end SqrtDiffusion.RhoStar
