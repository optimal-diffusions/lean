import DiffusionLower.Revision20261203.PreprocessingSineMaskedOracle
import DiffusionLower.Revision20261203.PreprocessingActualExposure

/-! Product training laws and true adaptive offline exposures for the
small-smoothing family. The data presented to a program are only the
observations, never their hidden clean orthants. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2300000

variable {r k N : ℕ}

instance sineNoisyTrainingLatentLaw_probability :
    IsProbabilityMeasure (sineNoisyTrainingLatentLaw r) :=
  inferInstanceAs (IsProbabilityMeasure ((sineTrainingLatentLaw r).prod
    ((stdGaussian (Euc r)).prod (gaussianReal 0 1))))

def actualSineDataset (h : ℝ) (W : Fin k → ℝ) (time : Fin N → ℝ)
    (latent : Fin N → SineNoisyTrainingLatent r) (X : SineBooks r k) : Fin N → SineReply r :=
  fun i => sineNoisyTraining h (time i) (fun j => (X j).1) (fun j => W (X j).2) (latent i)

theorem actualSineDataset_one_training_label {h : ℝ} (hh : 0<h)
    (W : Fin k → ℝ) (time : Fin N → ℝ) (latent : Fin N → SineNoisyTrainingLatent r)
    (X Y : SineBooks r k) (hY : ∀ i, X (trueOrthant (latent i).1.1)=Y (trueOrthant (latent i).1.1)) :
    actualSineDataset h W time latent X=actualSineDataset h W time latent Y := by
  funext i
  exact sine_noisy_training_reads_only_clean_orthant hh (time i) _ _ _ _ (latent i)
    (congrArg Prod.fst (hY i)) (congrArg (W ∘ Prod.snd) (hY i))

theorem actualSineDataset_law {h : ℝ} (hh : 0<h)
    (W : Fin k → ℝ) (time : Fin N → ℝ) (X : SineBooks r k) :
    (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).map (fun latent => actualSineDataset h W time latent X) =
      Measure.pi (fun i => (smoothed (physicalSinePrior h (fun j => (X j).1) (fun j => W (X j).2))
        (time i)).map physicalSineCoordinates) := by
  let ν := fun _ : Fin N => sineNoisyTrainingLatentLaw r
  let f := fun i : Fin N =>
    sineNoisyTraining h (time i) (fun j => (X j).1) (fun j => W (X j).2)
  have hf (i : Fin N) : Measurable (f i) := sineNoisyTraining_measurable _ _ _ _
  let _ (i : Fin N) : IsProbabilityMeasure (ν i) := sineNoisyTrainingLatentLaw_probability
  let _ (i : Fin N) : IsProbabilityMeasure ((ν i).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).2 inferInstance
  have H := Measure.pi_map_pi (μ:=ν) (f:=f) (fun i => (hf i).aemeasurable)
  have hL (i : Fin N) : (ν i).map (f i) =
      (smoothed (physicalSinePrior h (fun j => (X j).1) (fun j => W (X j).2))
        (time i)).map physicalSineCoordinates := sine_noisy_training_actual_law hh _ _ _
  simp_rw [hL] at H
  exact H

theorem actualSineDataset_joint_measurable (h : ℝ) (W : Fin k → ℝ) (time : Fin N → ℝ) :
    Measurable (fun p : SineBooks r k × (Fin N → SineNoisyTrainingLatent r) =>
      actualSineDataset h W time p.2 p.1) := by
  classical
  apply Measurable.of_eval
  intro i
  let f := fun X : SineBooks r k =>
    sineNoisyTraining h (time i) (fun j => (X j).1) (fun j => W (X j).2)
  intro E hE
  have he : (fun p : SineBooks r k × (Fin N → SineNoisyTrainingLatent r) =>
      actualSineDataset h W time p.2 p.1 i) ⁻¹' E =
      ⋃ X : SineBooks r k, {X} ×ˢ (Function.eval i ⁻¹' (f X ⁻¹' E)) := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
    change f p.1 (p.2 i)∈E ↔ _
    exact ⟨fun e => ⟨p.1,rfl,e⟩,fun ⟨X,hX,h⟩ => hX ▸ h⟩
  rw [he]
  refine MeasurableSet.iUnion (fun X => (measurableSet_singleton X).prod ?_)
  exact (sineNoisyTraining_measurable _ _ _ _ hE).preimage (measurable_pi_apply i)

theorem actualSineOffline_replenishes {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (A : Algorithm ((Fin N → SineReply r) × Ω) (SineQuery r) (SineReply r) O)
    {h : ℝ} (hh : 0<h) (T lo hi M B : ℝ) (time : Fin N → ℝ)
    (latent : Fin N → SineNoisyTrainingLatent r) (ω : Ω) (hk : 0<k) :
    let P := Measure.pi (fun _ : Orthant r => sineParameterLaw k)
    let F := sineMaskedSplitScore h T lo hi M B Finset.univ
    let j := fun i => trueOrthant (latent i).1.1
    let data := actualSineDataset h (fun i : Fin k => M*B^(i:ℕ)) time latent
    let pick := fun q => some (sineOracleIndex q)
    let expose := fun X => exposedThroughOffline A j ω (data X) (F X) pick
    let save := fun X => (data X,A.result (F X) (data X,ω))
    (P.prod P).map (fun z => (save z.1,z.1)) =
      (P.prod P).map (fun z => (save z.1,keepExposed (expose z.1) z.1 z.2)) := by
  intro P F j data pick expose save
  let _ := sineParameterLaw_probability hk
  have hData : Measurable data := by
    let S := SineBooks r k × (Fin N → SineNoisyTrainingLatent r)
    let f : S → Fin N → SineReply r := fun p =>
      actualSineDataset h (fun i : Fin k => M*B^(i:ℕ)) time p.2 p.1
    have hf : Measurable f := actualSineDataset_joint_measurable h _ time
    change Measurable (f ∘ (fun X => (X,latent)))
    exact hf.comp (measurable_id.prodMk measurable_const)
  have hF : Measurable (fun p : SineBooks r k × SineQuery r => F p.1 p.2) :=
    sineMaskedSplitScore_joint_measurable h T lo hi M B _
  have hPick (i : Orthant r) : MeasurableSet {q | pick q=some i} := by
    have he : {q | pick q=some i} = sineOracleIndex ⁻¹' {i} := by
      ext q
      simp [pick]
    rw [he]
    exact sineOracleIndex_measurable (measurableSet_singleton _)
  have hD (X Y : SineBooks r k) (hY : ∀ i, Y (j i)=X (j i)) : data Y=data X :=
    actualSineDataset_one_training_label hh _ _ _ _ _ hY
  have hQ (X Y : SineBooks r k) (q : SineQuery r) (hY : ∀ i, pick q=some i → Y i=X i) :
      F Y q=F X q := sineMaskedSplitScore_one_read h T lo hi M B _ _ _ q
        (fun _ => hY (sineOracleIndex q) rfl)
  exact actualOffline_unexposed_replenishment A j ω data F pick hData hF hPick hD hQ
    (fun _ : Orthant r => sineParameterLaw k)

end
end DiffusionLower.Revision20261203
