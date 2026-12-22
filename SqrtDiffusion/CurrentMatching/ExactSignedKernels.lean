import SqrtDiffusion.CurrentMatching.ExactSignedGap
import SqrtDiffusion.CurrentMatching.ExactPosteriorRisk
import DiffusionLower.Revision20261203.PreprocessingConditionalMetricKernels

/-! Jointly measurable actual finite target kernels for the repeated
signed-pair experiment, including clipped probabilities off the legal box. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactSigned
open DiffusionLower DiffusionLower.Revision20261203 ExactPosteriorPair
variable {M d : ℕ}

theorem measurable_trainingLabel (B : ℝ) :
    Measurable (fun p : Euc M × (Fin M × ℝ) => signedTrainingLabel B p.1 p.2) := by
  have hev : Measurable (fun p : Euc M × Fin M => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i =>
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin M → ℝ)))
  have hq : Measurable (fun p : Euc M × (Fin M × ℝ) => signedTrainingProbability B (p.1 p.2.1)) := by
    unfold signedTrainingProbability
    exact measurable_const.max (measurable_const.min
      ((measurable_const.add ((hev.comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).div_const B)).div_const 2))
  have hlt := measurableSet_lt (measurable_snd.comp measurable_snd) hq
  have hb : Measurable (fun p : Euc M × (Fin M × ℝ) =>
      if p.2.2 < signedTrainingProbability B (p.1 p.2.1) then true else false) :=
    Measurable.ite hlt measurable_const measurable_const
  apply (measurable_fst.comp measurable_snd).prodMk
  convert hb using 1
  funext p
  by_cases h : p.2.2 < signedTrainingProbability B (p.1 p.2.1) <;> simp [h]

def trainingKernel (B : ℝ) : Kernel (Euc M) (Fin M × Bool) :=
  (Kernel.id ×ₖ Kernel.const _ ((signedPairLabelSeed M).prod signedPairThresholdSeed)).map
    (fun p => signedTrainingLabel B p.1 p.2)

instance trainingKernel_markov [hM : NeZero M] (B : ℝ) : IsMarkovKernel (trainingKernel (M:=M) B) := by
  let _ := signedPairLabelSeed_probability (Nat.pos_of_ne_zero hM.out)
  exact Kernel.IsMarkovKernel.map _ (measurable_trainingLabel B)

theorem trainingKernel_apply (B : ℝ) (u : Euc M) : trainingKernel B u = signedTrainingLaw B u := by
  rw [trainingKernel,Kernel.map_apply _ (measurable_trainingLabel B),Kernel.prod_apply,
    Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (measurable_trainingLabel B) measurable_prodMk_left]
  rfl

def decodedKernel (B : ℝ) (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool)
    (δ : ℝ) : Kernel (Euc M) (Fin M × Bool) :=
  (((trainingKernel B).map (signedLabeledCenter zPlus zMinus) ×ₖ
    Kernel.const _ (stdGaussian (Euc d))).map
      (fun p : Euc d × Euc d => p.1 + Real.sqrt δ • p.2)).map
        (nearestDecoder (signedLabeledCenter zPlus zMinus) j₀)

instance decodedKernel_markov [NeZero M] (B : ℝ) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) : IsMarkovKernel (decodedKernel B zPlus zMinus j₀ δ) := by
  let := Kernel.IsMarkovKernel.map (trainingKernel (M:=M) B) (signedLabeledCenter_measurable zPlus zMinus)
  let := Kernel.IsMarkovKernel.map
    ((trainingKernel B).map (signedLabeledCenter zPlus zMinus) ×ₖ Kernel.const _ (stdGaussian (Euc d)))
    (show Measurable (fun p : Euc d × Euc d => p.1 + Real.sqrt δ • p.2) by fun_prop)
  exact Kernel.IsMarkovKernel.map _ (nearestDecoder_measurable _ _)

theorem decodedKernel_apply [NeZero M] (B : ℝ) (u : Euc M) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) : decodedKernel B zPlus zMinus j₀ δ u = decodedLaw B u zPlus zMinus j₀ δ := by
  let := Kernel.IsMarkovKernel.map (trainingKernel (M:=M) B) (signedLabeledCenter_measurable zPlus zMinus)
  rw [decodedKernel,Kernel.map_apply _ (nearestDecoder_measurable _ _),Kernel.map_apply _ (by fun_prop),
    Kernel.prod_apply,Kernel.map_apply _ (signedLabeledCenter_measurable _ _),trainingKernel_apply,Kernel.const_apply]
  rfl

def repeatedKernel [NeZero M] (B : ℝ) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) (J : ℕ) : Kernel (Euc M) (Fin J → Fin M × Bool) :=
  powerKernel (decodedKernel B zPlus zMinus j₀ δ) J

instance repeatedKernel_markov [NeZero M] (B : ℝ) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) (J : ℕ) : IsMarkovKernel (repeatedKernel B zPlus zMinus j₀ δ J) := by
  unfold repeatedKernel
  infer_instance

theorem repeatedKernel_apply [NeZero M] (B : ℝ) (u : Euc M) (zPlus zMinus : Fin M → Euc d)
    (j₀ : Fin M × Bool) (δ : ℝ) (J : ℕ) :
    repeatedKernel B zPlus zMinus j₀ δ J u = Measure.pi (fun _ : Fin J => decodedLaw B u zPlus zMinus j₀ δ) := by
  simp only [repeatedKernel,powerKernel_apply,decodedKernel_apply]

end SqrtDiffusion.CurrentMatching.ExactSigned
