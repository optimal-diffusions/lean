import DiffusionLower.Revision20261203.PreprocessingSinePhysicalAdapter
import DiffusionLower.Revision20261203.PreprocessingSineAbsoluteScales
import DiffusionLower.Revision20261203.PreprocessingSineAmbientMoment

/-! Physical version of the finite sine lower bound: all queries have
positive original variances, the dataset is physical, and conditional
TV is taken against the actual smoothed ambient target. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 300000

variable {r k N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

abbrev SinePhysicalOffline (r N : ℕ) (Ω S : Type*) [MeasurableSpace Ω] [MeasurableSpace S] :=
  Algorithm ((Fin N → Euc (r+1)) × Ω) (PositiveQuery (r+1)) (Euc (r+1)) S
abbrev SinePhysicalFresh (r N : ℕ) (S Λ : Type*) [MeasurableSpace S] [MeasurableSpace Λ] :=
  Algorithm (((Fin N → Euc (r+1)) × S) × Λ) (PositiveQuery (r+1)) (Euc (r+1)) (Euc (r+1))

def SineExperiment.physicalField (E : SineExperiment r k N Ω S) (X : SineBooks r k) : Field (r+1) :=
  sinePhysicalField E.mask E.cutoffTime E.cutoffLo E.cutoffHi E.minFreq E.spacing X
def SineExperiment.physicalOracle (E : SineExperiment r k N Ω S) (X : SineBooks r k)
    (q : PositiveQuery (r+1)) : Euc (r+1) := E.physicalField X q.val.1 q.val.2

theorem SineExperiment.physicalOracle_joint_measurable (E : SineExperiment r k N Ω S) :
    Measurable (fun p : SineBooks r k × PositiveQuery (r+1) => E.physicalOracle p.1 p.2) := by
  let f : SineBooks r k × Query (r+1) → Euc (r+1) :=
    fun p => E.physicalField p.1 p.2.1 p.2.2
  have hf : Measurable f := sinePhysicalField_joint_measurable _ _ _ _ _ _
  let g : SineBooks r k × PositiveQuery (r+1) → SineBooks r k × Query (r+1) :=
    Prod.map id Subtype.val
  have hg : Measurable g := measurable_id.prodMap measurable_subtype_coe
  change Measurable (f ∘ g)
  exact hf.comp hg

theorem SineExperiment.physical_dataset_law (E : SineExperiment r k N Ω S)
    (hh : 0<E.mask) (X : SineBooks r k) :
    (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).map
      (fun L => sineDecodeDataset (actualSineDataset E.mask E.frequency E.time L X)) =
    Measure.pi (fun i => smoothed (E.prior X) (E.time i)) := by
  let P := Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)
  let f := fun L => actualSineDataset E.mask E.frequency E.time L X
  have hf : Measurable f := (actualSineDataset_joint_measurable E.mask E.frequency E.time).comp
    (measurable_const.prodMk measurable_id)
  rw [show (fun L => sineDecodeDataset (actualSineDataset E.mask E.frequency E.time L X))=
      sineDecodeDataset ∘ f from rfl,← Measure.map_map sineDecodeDataset_measurable hf]
  change (P.map (fun L => actualSineDataset E.mask E.frequency E.time L X)).map sineDecodeDataset=_
  rw [actualSineDataset_law hh]
  let μ : Fin N → Measure (SineReply r) :=
    fun i => (smoothed (E.prior X) (E.time i)).map physicalSineCoordinates
  let _ : IsProbabilityMeasure (E.prior X) := physicalSinePrior_probability hh _ _
  let _ (i : Fin N) : IsProbabilityMeasure (μ i) := by
    let _ := isProbabilityMeasure_smoothed (E.prior X) (E.time i)
    exact (Measure.isProbabilityMeasure_map_iff physicalSineCoordinates_measurable.aemeasurable).2 inferInstance
  let _ (i : Fin N) : IsProbabilityMeasure ((μ i).map (physicalSineJoin (r:=r))) :=
    (Measure.isProbabilityMeasure_map_iff physicalSineJoin_measurable.aemeasurable).2 inferInstance
  change (Measure.pi μ).map (fun x i => physicalSineJoin (x i))=_
  rw [Measure.pi_map_pi (fun _ => physicalSineJoin_measurable.aemeasurable)]
  congr 1
  funext i
  unfold μ
  rw [Measure.map_map physicalSineJoin_measurable physicalSineCoordinates_measurable]
  rw [show physicalSineJoin ∘ (physicalSineCoordinates (r:=r))=id from funext physicalSineJoin_coords,
    Measure.map_id]

namespace SineExperiment

variable (E : SineExperiment r k N Ω S)
def datumPhysical (p : SineHistory r k N Ω) : Fin N → Euc (r+1) :=
  sineDecodeDataset (E.dataset p)

def savedPhysical (A : SinePhysicalOffline r N Ω S) (p : SineHistory r k N Ω) : S :=
  A.result (E.physicalOracle p.2) (E.datumPhysical p,p.1.2)

def outputPhysical (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (p : SineHistory r k N Ω × Λ) : Euc (r+1) :=
  F.result (E.physicalOracle p.1.2) ((E.datumPhysical p.1,E.savedPhysical A p.1),p.2)

def physicalQ (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (fresh : Measure Λ) (p : SineHistory r k N Ω) : Measure (Euc (r+1)) :=
  fresh.map (fun l => E.outputPhysical A F (p,l))

theorem outputPhysical_measurable (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ) :
    Measurable (E.outputPhysical A F) := by
  let H := SineHistory r k N Ω
  let G := SineBooks r k
  let D := Fin N → Euc (r+1)
  have hD : Measurable E.datumPhysical := sineDecodeDataset_measurable.comp E.measurable_dataset
  let p₀ : H → G × (D × Ω) := fun p => (p.2,(E.datumPhysical p,p.1.2))
  have hp₀ : Measurable p₀ := measurable_snd.prodMk (hD.prodMk (measurable_snd.comp measurable_fst))
  let f₀ : G × (D × Ω) → S := fun p => A.result (E.physicalOracle p.1) p.2
  have hf₀ : Measurable f₀ := A.measurable_result E.physicalOracle_joint_measurable
  have hS : Measurable (E.savedPhysical A) := by
    change Measurable (f₀ ∘ p₀)
    exact hf₀.comp hp₀
  let p₁ : H × Λ → G × ((D × S) × Λ) := fun p =>
    (p.1.2,((E.datumPhysical p.1,E.savedPhysical A p.1),p.2))
  have hp₁ : Measurable p₁ := (measurable_snd.comp measurable_fst).prodMk
    (((hD.prodMk hS).comp measurable_fst).prodMk measurable_snd)
  let f₁ : G × ((D × S) × Λ) → Euc (r+1) := fun p => F.result (E.physicalOracle p.1) p.2
  have hf₁ : Measurable f₁ := F.measurable_result E.physicalOracle_joint_measurable
  change Measurable (f₁ ∘ p₁)
  exact hf₁.comp hp₁

theorem physicalQ_probability (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (p : SineHistory r k N Ω) :
    IsProbabilityMeasure (E.physicalQ A F fresh p) := by
  have hf : Measurable (fun l => E.outputPhysical A F (p,l)) :=
    (E.outputPhysical_measurable A F).comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

def physicalTV (hh : 0<E.mask) (δ : ℝ) (A : SinePhysicalOffline r N Ω S)
    (F : SinePhysicalFresh r N S Λ) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (p : SineHistory r k N Ω) : ℝ :=
  let _ : IsProbabilityMeasure (E.prior p.2) := physicalSinePrior_probability hh _ _
  let _ := isProbabilityMeasure_smoothed (E.prior p.2) δ
  let _ := E.physicalQ_probability A F fresh p
  totalVariationDistance (smoothed (E.prior p.2) δ) (E.physicalQ A F fresh p)

def physicalSineExperiment (A : SinePhysicalOffline r N Ω S) (time : Fin N → ℝ)
    (h T lo hi M B : ℝ) : SineExperiment r k N Ω S :=
  ⟨nativeSineOffline A,time,h,T,lo,hi,M,B⟩

theorem physical_sine_conditional_native_comparison
    (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (time : Fin N → ℝ) (h T lo hi M B : ℝ) (hh : 0<h) (δ : ℝ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (p : SineHistory r k N Ω) (l : Λ) :
    let E : SineExperiment r k N Ω S := physicalSineExperiment A time h T lo hi M B
    E.offlineCost p=A.queryCount (E.physicalOracle p.2) (E.datumPhysical p,p.1.2) ∧
    E.onlineCost (nativeSineFresh F) (p,l)=F.queryCount (E.physicalOracle p.2)
      ((E.datumPhysical p,E.savedPhysical A p),l) ∧
    E.conditionalTV δ hh (nativeSineFresh F) fresh p≤E.physicalTV hh δ A F fresh p := by
  intro E
  have hc := nativeSine_exact_two_phase_counts A F (E.dataset p) p.1.2 l h T lo hi M B p.2
  refine ⟨hc.2.1,hc.2.2.1,?_⟩
  have hMap : E.conditionalOutput (nativeSineFresh F) fresh p=(E.physicalQ A F fresh p).map physicalSineCoordinates := by
    unfold conditionalOutput physicalQ
    have hf : Measurable (fun l => E.outputPhysical A F (p,l)) :=
      (E.outputPhysical_measurable A F).comp measurable_prodMk_left
    rw [Measure.map_map physicalSineCoordinates_measurable hf]
    congr 1
    funext j
    exact (nativeSine_exact_two_phase_counts A F (E.dataset p) p.1.2 j h T lo hi M B p.2).2.2.2
  let V := smoothed (E.prior p.2) δ
  let Q := E.physicalQ A F fresh p
  let _ : IsProbabilityMeasure (E.prior p.2) := physicalSinePrior_probability hh _ _
  let _ : IsProbabilityMeasure V := isProbabilityMeasure_smoothed _ _
  let _ : IsProbabilityMeasure Q := E.physicalQ_probability A F fresh p
  let _ : IsMarkovKernel (E.targetKernel δ) := E.targetKernel_markov δ hh
  have switch (U P Q : Measure (SineReply r)) [IsProbabilityMeasure U] [IsProbabilityMeasure P]
      [IsProbabilityMeasure Q] (he : P=Q) : totalVariationDistance U P=totalVariationDistance U Q := by
    subst Q
    rfl
  let _ : IsProbabilityMeasure (Q.map physicalSineCoordinates) :=
    (Measure.isProbabilityMeasure_map_iff physicalSineCoordinates_measurable.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (V.map physicalSineCoordinates) :=
    (Measure.isProbabilityMeasure_map_iff physicalSineCoordinates_measurable.aemeasurable).2 inferInstance
  let _ := E.conditionalOutput_probability (nativeSineFresh F) fresh p
  change totalVariationDistance (V.map physicalSineCoordinates) (E.conditionalOutput (nativeSineFresh F) fresh p)≤
    totalVariationDistance V Q
  rw [switch _ _ _ hMap]
  exact totalVariationDistance_map_le V Q physicalSineCoordinates physicalSineCoordinates_measurable

end SineExperiment
end
end DiffusionLower.Revision20261203
