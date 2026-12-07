import SqrtDiffusion.Diffusion.FilteredBrownianPath

/-! A filtered Brownian driver transports through an adapted observation when
the driver is recovered a.s. from that observation. No strong solution or
stopped law identification is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set
open Brownian
variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {a b : ℝ} (hab : a ≤ b)

/-- A genuine filtration-preserving observation transports the Brownian driver.
The a.e. recovery equality is an algebraic input for this generic transport
lemma; source weak-solution applications must derive it from their equation. -/
theorem IsFilteredBrownianPath.map_recovered
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    {G : Filtration (Icc a b) (inferInstance : MeasurableSpace Ξ)}
    {Q : Measure Ω} {B : Ω → VectorPath a b ι}
    (hB : IsFilteredBrownianPath hab F Q B)
    (Y : Ω → Ξ) (hY : Measurable Y) (R : Ξ → VectorPath a b ι) (hR : Measurable R)
    (hRadapted : StronglyAdapted G (fun t z => R z t))
    (hpast : ∀ (s : Icc a b) (A : Set Ξ), MeasurableSet[G s] A →
      MeasurableSet[F s] (Y ⁻¹' A))
    (hrecover : (fun omega => R (Y omega)) =ᵐ[Q] B) :
    IsFilteredBrownianPath hab G (Q.map Y) R := by
  let : IsProbabilityMeasure Q := hB.probability
  have hprob : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine ⟨hprob,hR,hRadapted,?_,?_⟩
  · have hm : Measurable (fun z => R z ⟨a,le_rfl,hab⟩) :=
      (ContinuousMap.measurable_eval _).comp hR
    apply (ae_map_iff hY.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr
    filter_upwards [hrecover,hB.initial] with omega he hzero
    simpa only [he] using hzero
  · intro s A hA
    have hAg : MeasurableSet A := (G.le s) A hA
    have hfuture : Measurable (fun z => vectorFuture s.property.1 s.property.2 (R z)) :=
      (measurable_vectorFuture s.property.1 s.property.2).comp hR
    rw [Measure.restrict_map hY hAg, Measure.map_map hfuture hY]
    simp only [Function.comp_def]
    have he : (fun omega => vectorFuture s.property.1 s.property.2 (R (Y omega)))
        =ᵐ[Q.restrict (Y ⁻¹' A)]
      (fun omega => vectorFuture s.property.1 s.property.2 (B omega)) := by
      filter_upwards [ae_restrict_of_ae hrecover] with omega heq
      rw [heq]
    rw [Measure.map_congr he, hB.future s (Y ⁻¹' A) (hpast s A hA), Measure.map_apply hY hAg]

/-- The canonical observation's raw-prefix filtration pulls back to the actual
solution filtration. This uses adaptedness of the observation, not any strong
representation by its Brownian driver. -/
theorem measurable_canonicalObservation_at
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    (Y : Ω → VectorPath a b ι) (hY : StronglyAdapted F (fun t omega => Y omega t))
    (s : Icc a b) :
    Measurable[F s, brownianHistoryFiltration (H := Unit) (ι := ι) hab s]
      (fun omega => ((),Y omega)) := by
  have hp : Measurable[F s] (fun omega => vectorPast (a := a) s.property.2 (Y omega)) := by
    let : MeasurableSpace Ω := F s
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    let r : Icc a b := ⟨t.val,t.property.1,t.property.2.trans s.property.2⟩
    have hrs : r ≤ s := t.property.2
    exact ((hY r).mono (F.mono hrs)).measurable
  have hm : Measurable[F s] (prefixObservation (H := Unit) s ∘ (fun omega => ((),Y omega))) :=
    measurable_const.prodMk hp
  change Measurable[F s, MeasurableSpace.comap (prefixObservation (H := Unit) s) inferInstance]
    (fun omega => ((),Y omega))
  rw [measurable_iff_comap_le]
  simpa only [MeasurableSpace.comap_comp] using hm.comap_le

/-- Every canonical-past event is an actual-past event after pullback. -/
theorem measurableSet_preimage_canonicalPast
    {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
    (Y : Ω → VectorPath a b ι) (hY : StronglyAdapted F (fun t omega => Y omega t))
    (s : Icc a b) (A : Set (Unit × VectorPath a b ι))
    (hA : MeasurableSet[brownianHistoryFiltration hab s] A) :
    MeasurableSet[F s] ((fun omega => ((),Y omega)) ⁻¹' A) :=
  measurable_canonicalObservation_at hab Y hY s hA

end SqrtDiffusion.Diffusion
