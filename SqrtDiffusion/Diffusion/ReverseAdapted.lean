import SqrtDiffusion.Diffusion.BrownianHistoryFiltration
import SqrtDiffusion.Diffusion.ReverseCutRecord

/-! # Adaptation of the actual reverse path and its full earlier record

All pointwise statements retain the original centered continuous forcing.
No initial marginal law or future information is added to the filtration.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseHistoryValue (t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2) t

omit [MeasurableSpace H] in
theorem reverseHistoryValue_prefix (t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryValue prior hD hm heta hab x t ω=
      reverseSolutionPath prior hD hm heta t.2.1
        (x (prefixObservation t ω).1,(prefixObservation t ω).2) ⟨t.val,t.2.1,le_rfl⟩ :=
  reverseSolutionPath_cut_value prior hD hm heta t.2.1 t.2.2 (x ω.1) ω.2

theorem adapted_reverseHistoryValue (hx : Measurable x) :
    Adapted (brownianHistoryFiltration hab) (reverseHistoryValue prior hD hm heta hab x) := by
  intro t
  have hshort : Measurable (fun p : H × VectorPath a t.val ι =>
      reverseSolutionPath prior hD hm heta t.2.1 (x p.1,p.2) ⟨t.val,t.2.1,le_rfl⟩) :=
    (measurable_reverseSolutionPath_eval prior hD hm heta t.2.1 _).comp
      ((hx.comp measurable_fst).prodMk measurable_snd)
  have he : reverseHistoryValue prior hD hm heta hab x t =
      (fun p : H × VectorPath a t.val ι => reverseSolutionPath prior hD hm heta t.2.1
        (x p.1,p.2) ⟨t.val,t.2.1,le_rfl⟩) ∘ prefixObservation t :=
    funext (reverseHistoryValue_prefix prior hD hm heta hab x t)
  rw [he]
  exact hshort.comp (measurable_prefixObservation_at hab t)

theorem stronglyAdapted_reverseHistoryValue (hx : Measurable x) :
    StronglyAdapted (brownianHistoryFiltration hab) (reverseHistoryValue prior hD hm heta hab x) :=
  (adapted_reverseHistoryValue prior hD hm heta hab x hx).stronglyAdapted

omit [MeasurableSpace H] in
theorem continuous_reverseHistoryValue (ω : H × VectorPath a b ι) :
    Continuous (fun t : Icc a b => reverseHistoryValue prior hD hm heta hab x t ω) :=
  (reverseSolutionPath prior hD hm heta hab (x ω.1,ω.2)).continuous

theorem isStronglyProgressive_reverseHistoryValue (hx : Measurable x) :
    IsStronglyProgressive (brownianHistoryFiltration hab) (reverseHistoryValue prior hD hm heta hab x) :=
  (stronglyAdapted_reverseHistoryValue prior hD hm heta hab x hx).isStronglyProgressive_of_continuous
    (continuous_reverseHistoryValue prior hD hm heta hab x)

theorem isProgressive_reverseHistoryValue (hx : Measurable x) :
    IsProgressive (brownianHistoryFiltration hab) (reverseHistoryValue prior hD hm heta hab x) :=
  (isStronglyProgressive_reverseHistoryValue prior hD hm heta hab x hx).isProgressive

def reverseHistoryDrift (t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  reverseDrift prior eta t.val (reverseHistoryValue prior hD hm heta hab x t ω)

theorem adapted_reverseHistoryDrift (hx : Measurable x) :
    Adapted (brownianHistoryFiltration hab) (reverseHistoryDrift prior hD hm heta hab x) := by
  intro t
  have hZ := adapted_reverseHistoryValue prior hD hm heta hab x hx t
  have hmean := (Channel.measurable_posteriorMean prior).comp ((measurable_const (a := (t:ℝ))).prodMk hZ)
  exact (hmean.const_smul (1+eta)).sub (hZ.const_smul eta)

omit [MeasurableSpace H] in
theorem continuous_reverseHistoryDrift (ω : H × VectorPath a b ι) :
    Continuous (fun t : Icc a b => reverseHistoryDrift prior hD hm heta hab x t ω) :=
  (continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).comp
    (continuous_subtype_val.prodMk (continuous_reverseHistoryValue prior hD hm heta hab x ω))

theorem isStronglyProgressive_reverseHistoryDrift (hx : Measurable x) :
    IsStronglyProgressive (brownianHistoryFiltration hab) (reverseHistoryDrift prior hD hm heta hab x) :=
  (adapted_reverseHistoryDrift prior hD hm heta hab x hx).stronglyAdapted.isStronglyProgressive_of_continuous
    (continuous_reverseHistoryDrift prior hD hm heta hab x)

theorem isProgressive_reverseHistoryDrift (hx : Measurable x) :
    IsProgressive (brownianHistoryFiltration hab) (reverseHistoryDrift prior hD hm heta hab x) :=
  (isStronglyProgressive_reverseHistoryDrift prior hD hm heta hab x hx).isProgressive

/-- The literal first projection of the existing full cut run. -/
def reverseHistoryRecord (_hab : a≤b) (x : H → EuclideanSpace ℝ ι)
    (t : Icc a b) (ω : H × VectorPath a b ι) : ReversePastRecord a t.val ι H :=
  (reverseCutRun prior hD hm heta t.2.1 t.2.2 x ω).1

omit [MeasurableSpace H] in
theorem reverseHistoryRecord_prefix (t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryRecord prior hD hm heta hab x t ω=
      reversePastRecord prior hD hm heta t.2.1 x (prefixObservation t ω) := by
  dsimp only [reverseHistoryRecord,reverseCutRun,reversePastRecord,prefixObservation]
  rw [reverseSolutionPath_past prior hD hm heta t.2.1 t.2.2]

theorem measurable_reverseHistoryRecord_at (hx : Measurable x) (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t] (reverseHistoryRecord prior hD hm heta hab x t) := by
  have he : reverseHistoryRecord prior hD hm heta hab x t=
      reversePastRecord prior hD hm heta t.2.1 x ∘ prefixObservation t :=
    funext (reverseHistoryRecord_prefix prior hD hm heta hab x t)
  rw [he]
  exact (measurable_reversePastRecord prior hD hm heta t.2.1 x hx).comp
    (measurable_prefixObservation_at hab t)

/-- Adding the entire solution past adds no information beyond the actual labelled Brownian past. -/
theorem reverseHistoryRecord_comap (hx : Measurable x) (t : Icc a b) :
    MeasurableSpace.comap (reverseHistoryRecord prior hD hm heta hab x t) inferInstance=
      brownianHistoryFiltration (H := H) (ι := ι) hab t := by
  apply le_antisymm (measurable_reverseHistoryRecord_at prior hD hm heta hab x hx t).comap_le
  have he : prefixObservation (H := H) (ι := ι) t=
      (fun r : ReversePastRecord a t.val ι H => (r.1,r.2.1)) ∘
        reverseHistoryRecord prior hD hm heta hab x t := rfl
  change MeasurableSpace.comap (prefixObservation t) inferInstance≤_
  rw [he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono ((measurable_fst.prodMk measurable_snd.fst).comap_le)

end SqrtDiffusion.Diffusion
