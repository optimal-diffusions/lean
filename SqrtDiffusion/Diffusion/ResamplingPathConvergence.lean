import SqrtDiffusion.Diffusion.ResamplingPathComparison
import SqrtDiffusion.Diffusion.ResamplingForcingConvergence
import SqrtDiffusion.Probability.FixedRadiusProbabilityLimit

/-! # Actual uniform path proximity on the original varying experiments

The forcing limit and both exit bounds are proved for the actual experiment.
No proximity or convergence premise is supplied to this source consumer.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Filter Brownian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] {D eta a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Actual interpolations approach the same-base reverse solution uniformly in probability.
The radius is fixed before its comparison coefficient and the mesh limit. -/
theorem tendsto_resamplingPath_distance_probability (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0≤eta) (hab : a<b) {r : ℝ} (hr : 0<r) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | r<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le
        (dyadicResamplingTimes hab.le n) h-
        resamplingReferencePath prior hD hm heta hab.le n h‖}) atTop (𝓝 0) := by
  let P (n : ℕ) := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let : ∀ n,IsProbabilityMeasure (P n) := by
    intro n
    dsimp [P,dyadicResamplingHistoryLaw]
    infer_instance
  let X (n : ℕ) (h : History (2^n)) := ‖resamplingInterpolationPath eta
    (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖
  let Y (n : ℕ) (h : History (2^n)) := ‖resamplingReferencePath prior hD hm heta hab.le n h‖
  let err (n : ℕ) (h : History (2^n)) := ‖resamplingForcingErrorPath prior
    (memLp_prior_of_nn_moment prior hm) eta (dyadicMeshWidth a b n) hab.le
    (dyadicResamplingTimes hab.le n) h‖
  let dist (n : ℕ) (h : History (2^n)) := ‖resamplingInterpolationPath eta
    (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h-
    resamplingReferencePath prior hD hm heta hab.le n h‖
  let B := ∫ p,‖reverseSolutionPath prior hD hm heta hab.le p‖^2
    ∂(Channel.outputLaw prior a).prod (vectorPathLaw hab.le ι)
  apply tendsto_probability_of_fixed_radius P X Y err dist
    (B := B) (integral_nonneg (fun _ => sq_nonneg _))
    (fun e he => resamplingInterpolation_uniformly_tight prior
      (memLp_prior_of_nn_moment prior hm) eta heta hab he)
    (fun n R hR => resamplingReferencePath_exit_probability_le prior hD hm heta hab.le n hR)
    ?_ (fun _ hr' => tendsto_resamplingForcingError_probability prior
      (memLp_prior_of_nn_moment prior hm) eta heta hab hr') r hr
  intro R _hR
  obtain ⟨C,hC,hcover⟩ := exists_resamplingPathComparison_event_cover prior hD hm heta hab R
  refine ⟨C,hC,fun n lambda _hlambda => ?_⟩
  exact (measureReal_mono (hcover n lambda)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

end SqrtDiffusion.Diffusion
