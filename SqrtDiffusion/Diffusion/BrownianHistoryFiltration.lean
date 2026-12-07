import SqrtDiffusion.Diffusion.BrownianVectorCut
import Mathlib.Probability.Process.Adapted

/-! # The full-prefix Brownian filtration retaining arbitrary measurable labels

The raw filtration is the pullback along the entire prefix observation.
It neither discards initial null information nor assumes topology on labels.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def prefixObservation (t : Icc a b) (ω : H × VectorPath a b ι) : H × VectorPath a t.val ι :=
  (ω.1,vectorPast (a := a) t.2.2 ω.2)

def brownianValue (t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι := ω.2 t

theorem measurable_prefixObservation (t : Icc a b) :
    Measurable (prefixObservation (H := H) (ι := ι) t) :=
  measurable_fst.prodMk ((measurable_vectorPast t.2.2).comp measurable_snd)

omit [MeasurableSpace H] in
theorem prefixObservation_restrict {s t : Icc a b} (hst : s≤t) (ω : H × VectorPath a b ι) :
    prefixObservation s ω =
      ((prefixObservation t ω).1,vectorPast (a := a) hst (prefixObservation t ω).2) := by
  apply Prod.ext rfl
  ext u
  rfl

private theorem prefix_comap_mono {s t : Icc a b} (hst : s≤t) :
    MeasurableSpace.comap (prefixObservation (H := H) (ι := ι) s) inferInstance ≤
      MeasurableSpace.comap (prefixObservation (H := H) (ι := ι) t) inferInstance := by
  let R : H × VectorPath a t.val ι → H × VectorPath a s.val ι :=
    fun p => (p.1,vectorPast (a := a) hst p.2)
  have hR : Measurable R := measurable_fst.prodMk ((measurable_vectorPast hst).comp measurable_snd)
  have he : prefixObservation (H := H) (ι := ι) s = R ∘ prefixObservation t :=
    funext (prefixObservation_restrict hst)
  rw [he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hR.comap_le

/-- Original absolute-time filtration, keeping the entire label and path prefix. -/
def brownianHistoryFiltration (_hab : a≤b) :
    Filtration (Icc a b) (inferInstance : MeasurableSpace (H × VectorPath a b ι)) where
  seq t := MeasurableSpace.comap (prefixObservation t) inferInstance
  mono' := fun _ _ hst => prefix_comap_mono hst
  le' t := (measurable_prefixObservation t).comap_le

theorem brownianHistoryFiltration_eq (hab : a≤b) (t : Icc a b) :
    brownianHistoryFiltration (H := H) (ι := ι) hab t=
      MeasurableSpace.comap (prefixObservation t) inferInstance := rfl

theorem measurable_prefixObservation_at (hab : a≤b) (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t] (prefixObservation (H := H) (ι := ι) t) :=
  comap_measurable _

/-- Arbitrary measurable label functions are measurable at every original time. -/
theorem measurable_label_at (hab : a≤b) (t : Icc a b) {X : Type*} [MeasurableSpace X]
    (f : H → X) (hf : Measurable f) :
    Measurable[brownianHistoryFiltration hab t] (fun ω : H × VectorPath a b ι => f ω.1) :=
  hf.comp (measurable_prefixObservation_at (H := H) (ι := ι) hab t).fst

theorem measurable_brownianValue_at (hab : a≤b) {s t : Icc a b} (hst : s≤t) :
    Measurable[brownianHistoryFiltration hab t] (brownianValue (H := H) (ι := ι) s) := by
  have hm := (ContinuousMap.measurable_eval (⟨s.val,s.2.1,hst⟩ : Icc a t.val)).comp
    (measurable_snd.comp (measurable_prefixObservation_at (H := H) (ι := ι) hab t))
  exact hm

theorem measurable_brownianCoordinate_at (hab : a≤b) {s t : Icc a b} (hst : s≤t) (i : ι) :
    Measurable[brownianHistoryFiltration hab t] (fun ω : H × VectorPath a b ι => brownianValue s ω i) :=
  (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (measurable_brownianValue_at hab hst)

/-- The genuine label-enlarged natural sigma algebra, with all original times through t. -/
theorem brownianHistoryFiltration_eq_natural (hab : a≤b) (t : Icc a b) :
    brownianHistoryFiltration (H := H) (ι := ι) hab t =
      MeasurableSpace.comap (Prod.fst : H × VectorPath a b ι → H) inferInstance ⊔
      ⨆ (s : Icc a b) (_ : s≤t), MeasurableSpace.comap (brownianValue (H := H) (ι := ι) s) inferInstance := by
  apply le_antisymm
  · change (MeasurableSpace.prod (inferInstance : MeasurableSpace H)
      (inferInstance : MeasurableSpace (VectorPath a t.val ι))).comap (prefixObservation t) ≤ _
    rw [MeasurableSpace.prod,MeasurableSpace.comap_sup]
    apply sup_le
    · simpa only [MeasurableSpace.comap_comp,Function.comp_def,prefixObservation]
        using (le_sup_left : MeasurableSpace.comap (Prod.fst : H × VectorPath a b ι → H) inferInstance ≤
          MeasurableSpace.comap (Prod.fst : H × VectorPath a b ι → H) inferInstance ⊔ _)
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp_rw [MeasurableSpace.comap_iSup]
      apply iSup_le
      intro u
      rw [MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
      have he : (fun w : VectorPath a t.val ι => w u) ∘ Prod.snd ∘ prefixObservation (H := H) t =
          brownianValue (H := H) (ι := ι) (⟨u.val,u.2.1,u.2.2.trans t.2.2⟩ : Icc a b) := rfl
      rw [he]
      exact le_sup_of_le_right (le_iSup_of_le _ (le_iSup_of_le u.2.2 le_rfl))
  · apply sup_le
    · exact (measurable_label_at (H := H) (ι := ι) hab t id measurable_id).comap_le
    · apply iSup_le
      intro s
      apply iSup_le
      intro hst
      exact (measurable_brownianValue_at hab hst).comap_le

theorem adapted_brownianValue (hab : a≤b) :
    Adapted (brownianHistoryFiltration hab) (brownianValue (H := H) (ι := ι)) :=
  fun _ => measurable_brownianValue_at hab le_rfl

theorem stronglyAdapted_brownianValue (hab : a≤b) :
    StronglyAdapted (brownianHistoryFiltration hab) (brownianValue (H := H) (ι := ι)) :=
  (adapted_brownianValue hab).stronglyAdapted

omit [MeasurableSpace H] in
theorem continuous_brownianValue (ω : H × VectorPath a b ι) :
    Continuous (fun t : Icc a b => brownianValue t ω) := ω.2.continuous

theorem isStronglyProgressive_brownianValue (hab : a≤b) :
    IsStronglyProgressive (brownianHistoryFiltration hab) (brownianValue (H := H) (ι := ι)) :=
  (stronglyAdapted_brownianValue hab).isStronglyProgressive_of_continuous continuous_brownianValue

theorem isProgressive_brownianValue (hab : a≤b) :
    IsProgressive (brownianHistoryFiltration hab) (brownianValue (H := H) (ι := ι)) :=
  (isStronglyProgressive_brownianValue hab).isProgressive

end SqrtDiffusion.Diffusion
