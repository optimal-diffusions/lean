import DiffusionLower.Revision20261203.PreprocessingCommonTrainingProduct
import DiffusionLower.Revision20261203.AmbientTrueLaws
import DiffusionLower.Revision20261203.PreprocessingDiffusionData

/-! Match the small-tolerance common training argument to the truly
normalized tail and logistic bulk of the original ambient pair. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

def normalizedCommonAmbientTail (r R b β : ℝ) : Measure ℝ :=
  ENNReal.ofReal β⁻¹ • compactTailPrior r R b

theorem normalizedCommonAmbientTail_probability {r R b β : ℝ} (hr : 0<r) (hrR : r≤R)
    (hb : 0≤b) (hβ : 0<β) (hMass : b*log (R/r)=β) :
    IsProbabilityMeasure (normalizedCommonAmbientTail r R b β) := by
  have h := compact_prior_probability hr hrR hb (by norm_num : (0:ℝ)≤0) (inv_nonneg.2 hβ.le)
    (show (0:ℝ)+β⁻¹*(b*log (R/r))=1 by rw [hMass,zero_add,inv_mul_cancel₀ hβ.ne'])
  simpa [normalizedCommonAmbientTail,compactPrior] using h

theorem ambientLatent_common_training_mixture {r R b β h : ℝ} (hβ : 0<β) (hh : 0≤1+h) :
    ambientLatent r R b β h =
      commonTrainingMixture (Measure.dirac 0) (normalizedCommonAmbientTail r R b β) ((1+h)*β) := by
  unfold ambientLatent compactPrior commonTrainingMixture normalizedCommonAmbientTail
  rw [smul_smul,← ENNReal.ofReal_mul (mul_nonneg hh hβ.le)]
  have hEq : (1+h)*β*β⁻¹=1+h := by field_simp [hβ.ne']
  rw [hEq]

def commonAmbientLogisticConvolution (s : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (ambientLogisticLaw s)).map (fun p => p.1+p.2)

theorem commonAmbientLogisticConvolution_probability (s : ℝ) (hs : 0<s) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (commonAmbientLogisticConvolution s μ) := by
  let _ := ambient_logistic_probability hs
  unfold commonAmbientLogisticConvolution
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem ambientTruePrior_common_training_mixture {s r R b β h : ℝ} (hs : 0<s)
    (hr : 0<r) (hrR : r≤R) (hb : 0≤b) (hβ : 0<β) (hMass : b*log (R/r)=β)
    (hh : 0≤1+h) :
    ambientTruePrior s r R b β h =
      commonTrainingMixture (commonAmbientLogisticConvolution s (Measure.dirac 0))
        (commonAmbientLogisticConvolution s (normalizedCommonAmbientTail r R b β)) ((1+h)*β) := by
  let _ := ambient_logistic_probability hs
  let _ := normalizedCommonAmbientTail_probability hr hrR hb hβ hMass
  let f := fun p : ℝ × ℝ => p.1+p.2
  have hf : Measurable f := by unfold f; fun_prop
  unfold ambientTruePrior commonAmbientLogisticConvolution
  rw [ambientLatent_common_training_mixture hβ hh]
  simp only [commonTrainingMixture,Measure.add_prod,Measure.prod_smul_left]
  change Measure.map f _ = _ • Measure.map f _ + _ • Measure.map f _
  rw [Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable,Measure.map_smul _ hf.aemeasurable]

theorem commonTrainingMixture_observe {d : ℕ} (kind : TrainingKind) (δ : ℝ)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (p : ℝ) :
    diffusionObservation kind δ (commonTrainingMixture P Q p) =
      commonTrainingMixture (diffusionObservation kind δ P) (diffusionObservation kind δ Q) p := by
  unfold commonTrainingMixture
  exact diffusionObservation_mixture kind δ P Q ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end
end DiffusionLower.Revision20261203
