import SqrtDiffusion.Diffusion.ResamplingPathConvergence
import SqrtDiffusion.Probability.VaryingExperimentLaw

/-! # The constructed reverse solution transports the actual channel endpoint law

Finite-chain channel laws and proved full-path proximity identify the endpoint.
No equation uniqueness, desired law or proximity estimate is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Brownian
open scoped ENNReal Topology
variable {ι : Type*} [Fintype ι] {D eta a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta)

/-- The actual original-product endpoint has law q_b, including a singleton interval. -/
theorem reverseSolutionPath_endpoint_law (hab : a≤b) :
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
      (fun p => reverseSolutionPath prior hD hm heta hab p ⟨b,hab,le_rfl⟩) =
      Channel.outputLaw prior b := by
  rcases hab.eq_or_lt with heq | hab'
  · subst b
    simp only [reverseSolutionPath_initial]
    simpa only [measure_univ,one_smul] using
      (Measure.map_fst_prod (μ := Channel.outputLaw prior a) (ν := vectorPathLaw le_rfl ι))
  · let P (n : ℕ) := dyadicResamplingHistoryLaw prior eta hab n (2^n)
    let : ∀ n,IsProbabilityMeasure (P n) := by
      intro n
      dsimp [P,dyadicResamplingHistoryLaw]
      infer_instance
    let X (n : ℕ) : History (2^n) → E := resamplingNodeState eta (dyadicMeshWidth a b n)
      (dyadicResamplingTimes hab n) (Fin.last (2^n))
    let Y (n : ℕ) (h : History (2^n)) :=
      resamplingReferencePath prior hD hm heta hab n h ⟨b,hab,le_rfl⟩
    have hX (n : ℕ) : Measurable (X n) := measurable_resamplingNodeState _ _ _ _
    have hY (n : ℕ) : Measurable (Y n) :=
      (ContinuousMap.measurable_eval _).comp
        (measurable_resamplingReferencePath prior hD hm heta hab n)
    have hmu (n : ℕ) : (P n).map (X n)=Channel.outputLaw prior b := by
      simpa only [Fin.val_last,dyadicMeshPoint_last] using
        dyadicResamplingNodeState_law prior eta heta hab' n (Fin.last (2^n))
    have hnu (n : ℕ) : (P n).map (Y n)=
        ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
          (fun p => reverseSolutionPath prior hD hm heta hab p ⟨b,hab,le_rfl⟩) := by
      change (P n).map ((fun z : VectorPath a b ι => z ⟨b,hab,le_rfl⟩) ∘
        resamplingReferencePath prior hD hm heta hab n)=_
      rw [←Measure.map_map (ContinuousMap.measurable_eval _)
        (measurable_resamplingReferencePath prior hD hm heta hab n),resamplingReferencePath_law,
        Measure.map_map (ContinuousMap.measurable_eval _)
          (measurable_reverseSolutionPath prior hD hm heta hab)]
      rfl
    apply (measure_eq_of_varying_proximity P X Y hX hY hmu hnu ?_).symm
    intro epsilon hepsilon
    apply squeeze_zero (fun _ => measureReal_nonneg) ?_
      (tendsto_resamplingPath_distance_probability prior hD hm heta hab' hepsilon)
    intro n
    apply measureReal_mono (μ := P n)
    intro h hh
    have hnode := resamplingInterpolationPath_dyadic_node (eta := eta) hab' n h (Fin.last (2^n))
    have ht : dyadicResamplingTimes hab n (Fin.last (2^n)) = (⟨b,hab,le_rfl⟩ : Icc a b) := by
      apply Subtype.ext
      exact dyadicMeshPoint_last a b n
    rw [ht] at hnode
    have hn := ContinuousMap.norm_coe_le_norm
      (resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab (dyadicResamplingTimes hab n) h-
        resamplingReferencePath prior hD hm heta hab n h) ⟨b,hab,le_rfl⟩
    change epsilon<‖X n h-Y n h‖ at hh
    change epsilon<_
    apply lt_of_lt_of_le hh
    simpa only [ContinuousMap.sub_apply,hnode] using hn
end SqrtDiffusion.Diffusion
