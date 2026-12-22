import SqrtDiffusion.CurrentUpper.SiteIndexedLaw
import SqrtDiffusion.November.PersistenceRecordedTrace

/-! Integrate the conditional site-array identity over the one physical
state path, and retain the complete exact comparison-history law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.November
open scoped ENNReal
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

theorem siteIndexed_physical_history_law {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (grid : X → Path N Z) (hg : Measurable grid)
    (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (n : ℕ) :
    (P.prod T).map (fun w => siteIndexedRecorded D pad (grid w.1,w.2) n)=
      (P.prod T).map (fun w => recorded D pad (grid w.1,w.2) n) := by
  have hs : Measurable (fun w : X × (ℕ → Ξ) => siteIndexedRecorded D pad (grid w.1,w.2) n):=
    (measurable_siteIndexedRecorded D pad hD n).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable (fun w : X × (ℕ → Ξ) => recorded D pad (grid w.1,w.2) n):=
    (measurable_recorded D pad hD n).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  apply Measure.ext_of_lintegral
  intro F hF
  have hfs : Measurable (fun w : X × (ℕ → Ξ) => F (siteIndexedRecorded D pad (grid w.1,w.2) n)):=hF.comp hs
  have hfr : Measurable (fun w : X × (ℕ → Ξ) => F (recorded D pad (grid w.1,w.2) n)):=hF.comp hr
  rw [lintegral_map hF hs,lintegral_map hF hr,
    lintegral_prod _ hfs.aemeasurable,lintegral_prod _ hfr.aemeasurable]
  exact lintegral_congr fun x => siteIndexed_history_lintegral D pad hD T τ hT (grid x) n F hF

theorem siteIndexed_recorded_physical_law {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (grid : X → Path N Z) (hg : Measurable grid)
    (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (fresh : FreshCuts T τ) (K : Site N × Site N → Kernel Z Z) [∀ i,IsMarkovKernel (K i)]
    (markov : DeterministicMarkov (P.map grid) K) (diag : ∀ s,K (s,s)=Kernel.id)
    (selector : Kernel (State N Z) (Level J)) (predictor : Kernel (State N Z × Level J) A)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (row : ∀ x : State N Z,x.1.val<N → τ.map (fun w => D (x,w))=(selector ⊗ₖ predictor) x)
    (n : ℕ) :
    MeasurePreserving (fun w : X × (ℕ → Ξ) => siteIndexedRecorded D pad (grid w.1,w.2) n) (P.prod T)
      (exactLaw selector predictor pad (pairRows K) (initialMarginal (P.map grid)) n) := by
  refine ⟨(measurable_siteIndexedRecorded D pad hD n).comp
    ((hg.comp measurable_fst).prodMk measurable_snd),?_⟩
  exact (siteIndexed_physical_history_law P grid hg D pad hD T τ fresh n).trans
    (persistence_recorded_physical_law P grid hg D pad hD T τ fresh K markov diag selector predictor row n).map_eq

end SqrtDiffusion.CurrentUpper
