import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatAccuracy
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathTilt
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLBayesTilt
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferHeat

/-! F.3 on the exact named heatRowKL of the manuscript. This file removes
the log-potential and output-row identifications; only qualitative Gaussian
domination is exposed as a parameter to the final comparison. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem numericalReference_eq_physical (π : Measure V) [IsProbabilityMeasure π] (v u : ℝ) (y : V) :
    optimalClippedReference π v u y =
      uncutPhysicalFORSKernel (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u) y := by
  rw [uncutPhysicalFORSKernel_eq_pointwise]
  unfold optimalClippedReference physicalFORSPointwiseLaw physicalFORSClippedLaw
  have h1 : physicalFORSHotMean v u (exactVarianceScore π) y = idealProposalCenter π v u y := by
    simp only [physicalFORSHotMean,idealProposalCenter,heatDelta,exactVarianceScore_at_time]
  have h2 : physicalFORSHotDenoiser v (exactVarianceScore π) y = heatDenoiser π v y := by
    simp only [physicalFORSHotDenoiser,heatDenoiser,exactVarianceScore_at_time]
  rw [h1,h2]
  dsimp only
  apply congrArg (fun w => (CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u)).tilted w)
  funext x
  exact (truePathMark_clipped_potential π (by norm_num : (0:ℝ)<1) v u y _ _ x).symm

theorem heatRowKL_eq_condKernel_optimal (π : Measure V) [IsProbabilityMeasure π] {v u : ℝ}
    (hvu : v<u) :
    heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u) =
    ∫⁻ y, klDiv ((heatBridgeJoint π v u).condKernel y) (optimalClippedReference π v u y)
      ∂Oracle.physicalOutputLaw π v := by
  let : IsProbabilityMeasure (Oracle.physicalOutputLaw π v) := by
    unfold Oracle.physicalOutputLaw
    exact Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable |>.mpr inferInstance
  let J := heatBridgeJoint π v u
  let Q := uncutPhysicalFORSKernel (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u)
  have hj : Oracle.physicalOutputLaw π v ⊗ₘ J.condKernel= J := by
    rw [←show J.fst=Oracle.physicalOutputLaw π v from heatBridgeJoint_fst π hvu.le]
    exact Measure.disintegrate _ _
  unfold heatRowKL
  change klDiv J (Oracle.physicalOutputLaw π v ⊗ₘ Q) = _
  rw [←hj,CCDR.fors_kl_compProd_eq_lintegral_kl]
  apply lintegral_congr
  intro y
  rw [numericalReference_eq_physical]

theorem heatRowKL_exact_of_domination (π : Measure V) [IsProbabilityMeasure π]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D)
    {v u δ ds s : ℝ} (hvu : v<u) (hδ : 0<δ) (hv : v≤ -Real.log δ/2)
    (hd : 1≤ds) (hds : Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds)
    (hs : 1≤s)
    (hmesh : sourceNumericalMesh*(ds*s+s^2)*heatDelta v u ≤ Oracle.noiseVariance u)
    (hdom : ∀ᵐ y ∂Oracle.physicalOutputLaw π v, ∃ c : ℝ≥0∞, c≠∞ ∧
      CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u) ≤ c • (heatBridgeJoint π v u).condKernel y) :
    heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (v,u) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  rw [heatRowKL_eq_condKernel_optimal π hvu]
  apply physicalHeat_F3_accuracy_of_Bayes π hvu hδ hv hd hds hs hmesh _ hdom
  filter_upwards [heatBridge_condKernel_eq_tilted_proposal π hvu] with y hy
  exact hy.trans (truePathMark_tilted π hD hm hvu y _ (heatPairVariance_pos hvu).le).symm

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
