import DiffusionLower.Revision20261203.PreprocessingSineAdmitted
import DiffusionLower.Revision20261203.PreprocessingDiffusionData

/-! The very-small-smoothing experiment really gives the sampler iid
physical clean or endpoint-smoothed observations and independent
algorithm seeds. Optional latent representation is analysis-only. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 600000

variable {r k N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def sineTrainingTime (kind : TrainingKind) (δ : ℝ) : ℝ :=
  match kind with
  | .clean => 0
  | .endpoint => δ

private theorem sine_smoothed_zero (P : Measure (Euc (r+1))) : smoothed P 0=P := by
  rw [smoothed]
  simp only [sqrt_zero,zero_smul,add_zero]
  exact measurePreserving_fst.map_eq

theorem sineTrainingTime_is_observation (kind : TrainingKind) (δ : ℝ) (P : Measure (Euc (r+1))) :
    smoothed P (sineTrainingTime kind δ)=diffusionObservation kind δ P := by
  cases kind
  · exact sine_smoothed_zero P
  · rfl

namespace SineExperiment

variable (E : SineExperiment r k N Ω S)
def observedSineHistory (X : SineBooks r k) (p : SineOfflineSeed r N Ω) :
    (Fin N → Euc (r+1)) × Ω :=
  (E.datumPhysical (p,X),p.2)
theorem observedSineHistory_measurable (X : SineBooks r k) : Measurable (E.observedSineHistory X) := by
  have hD : Measurable E.datumPhysical := sineDecodeDataset_measurable.comp E.measurable_dataset
  have hg : Measurable (fun p : SineOfflineSeed r N Ω => (p,X)) := measurable_id.prodMk measurable_const
  exact (hD.comp hg).prodMk measurable_snd

theorem observedSineHistory_law (hh : 0<E.mask) (X : SineBooks r k) (offline : Measure Ω)
    [IsProbabilityMeasure offline] :
    let σ := (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
    σ.map (E.observedSineHistory X)=((Measure.pi (fun i => smoothed (E.prior X) (E.time i))).prod offline) := by
  intro σ
  let μ := Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)
  let f := fun l => sineDecodeDataset (actualSineDataset E.mask E.frequency E.time l X)
  have hf : Measurable f := sineDecodeDataset_measurable.comp
    ((actualSineDataset_joint_measurable _ _ _).comp (measurable_const.prodMk measurable_id) :
      Measurable (fun p : Fin N → SineNoisyTrainingLatent r => actualSineDataset E.mask E.frequency E.time p X))
  change (μ.prod offline).map (Prod.map f id)=_
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  exact congrArg (fun P => P.prod offline) (E.physical_dataset_law hh X)

theorem observedSineHistory_law_iid
    (kind : TrainingKind) (δ : ℝ) (hTime : ∀ i, E.time i=sineTrainingTime kind δ)
    (hh : 0<E.mask) (X : SineBooks r k) (offline : Measure Ω)
    [IsProbabilityMeasure offline] :
    let σ := (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
    σ.map (E.observedSineHistory X)=((Measure.pi (fun _ : Fin N => diffusionObservation kind δ (E.prior X))).prod offline) := by
  intro σ
  rw [E.observedSineHistory_law hh X offline]
  simp_rw [hTime,sineTrainingTime_is_observation]

theorem observedSineHistory_fresh_law
    (kind : TrainingKind) (δ : ℝ) (hTime : ∀ i, E.time i=sineTrainingTime kind δ)
    (hh : 0<E.mask) (X : SineBooks r k) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh] :
    let σ := (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
    (σ.prod fresh).map (Prod.map (E.observedSineHistory X) id)=
      (((Measure.pi (fun _ : Fin N => diffusionObservation kind δ (E.prior X))).prod offline).prod fresh) := by
  intro σ
  rw [← Measure.map_prod_map _ _ (E.observedSineHistory_measurable X) measurable_id,
    Measure.map_id,E.observedSineHistory_law_iid kind δ hTime hh X offline]

end SineExperiment
end
end DiffusionLower.Revision20261203
