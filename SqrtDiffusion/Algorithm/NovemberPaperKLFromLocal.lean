import SqrtDiffusion.Algorithm.NovemberPaperKLActualConclusion
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLHeatChain

/-! The final KL statement is now reduced to one literal finite sum of
true adjacent heat-joint KL defects. There is no assumption of warm start,
branch coupling, or abstract fallback law. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem paperFORSClock_eq_paidClock (C : ℝ) (i : ℕ) :
    X.paperFORSClock C i = X.forsPaidClock (X.paperFORSCount C) i := by
  simp only [paperFORSClock,forsPaidClock,forsReverseTime,Nat.sub_sub]

theorem finalKL_accuracy_of_local_sum (C : ℝ) (hC : 1≤C)
    {H A : ℝ} (hH : 0≤H) (hA : 0≤A) (hacc : PaperUniformPhysicalAccuracy B H)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ))
    (hd : Channel.intrinsicDimension (Fintype.card (Fin d)) X.δ prior.support ≤ X.ds)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hraw : ∀ t ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z -
            Oracle.physicalScore prior t z‖^2) ∂Oracle.physicalOutputLaw prior t) ≤
        ENNReal.ofReal (εsc^2))
    (hLocal : let k := X.paperFORSCount C
      (∑ i ∈ Finset.range k, heatRowKL prior score hs (X.forsClock k (i+1),X.forsClock k i)) ≤
        ENNReal.ofReal (A*(X.ξ^2+X.L*εsc^2))) :
    klDiv (gaussianVarianceTarget prior X.δ)
      ((X.finalKLInput B C).map (fun w => (ScoreProgram.run score (X.finalKLProgram B C w)).1)) ≤
        ENNReal.ofReal ((15*H+4+A)*X.L*(X.ξ^2+X.L^6/X.η*(εsc^2))) := by
  let k := X.paperFORSCount C
  have hL : 0<X.L := (by norm_num : (0:ℝ)<2).trans (X.L_gt_two B)
  have hd1 := X.intrinsicOne
  have hk : 0 < k := X.forsCount_pos (by positivity : 0<C*(X.ds+X.L)*X.L)
  have heq : X.paperFORSUncut C score =
      uncutPhysicalFORSEndpoint score X.a (X.forsPaidClock k) k := by
    unfold paperFORSUncut
    rw [show X.paperFORSClock C = X.forsPaidClock k from funext (X.paperFORSClock_eq_paidClock C)]
  have h := X.forsUncutKL_le_sum_local prior hm score hs hk
  rw [←heq] at h
  have hApos : 0 ≤ A*(X.ξ^2+X.L*εsc^2) := by positivity
  have hh := h.trans (add_le_add_right hLocal (ENNReal.ofReal (X.ξ^2/2)))
  rw [←ENNReal.ofReal_add (by positivity) hApos] at hh
  have hFin := (hh.trans_lt ENNReal.ofReal_lt_top).ne
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have hKL : (klDiv (gaussianVarianceTarget prior X.δ) (X.paperFORSUncut C score)).toReal ≤
      (A+1)*(X.ξ^2+X.L*εsc^2) :=
    hb.trans (by nlinarith only [sq_nonneg X.ξ, mul_nonneg hL.le (sq_nonneg εsc)])
  have Hbound := X.finalKL_accuracy_of_source B C hH (show 0≤A+1 by linarith) hacc
    prior hm hd score hs εsc hraw hFin hKL
  exact Hbound.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
