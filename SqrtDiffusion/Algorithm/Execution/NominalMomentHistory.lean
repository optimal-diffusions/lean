import SqrtDiffusion.Algorithm.Execution.NominalMomentProbability
import SqrtDiffusion.Algorithm.Execution.DominatedHistoryTransfer

/-! # Nominal-moment events on finite, unnormalized histories

The whole history law is retained. Its displayed point projection is dominated
by `K • q_u`; the bound uses one factor K and never normalizes a reaching event. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (μ : Measure H) (z : H → EuclideanSpace ℝ ι) (hz : Measurable z)
include hz

theorem nominalMoment_history_measure_le {u δ K : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    μ {h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  have h := dominatedHistory_event_le_min μ (Channel.outputLaw prior u) z hz
    (ENNReal.ofReal K) (ENNReal.ofReal (Real.exp (-p))) hdom
    (measurableSet_nominalMomentBad_fixed prior u _)
    (nominalMoment_bad_measure_le prior hδ hu p)
  rw [← ENNReal.ofReal_mul hK] at h
  exact h

theorem nominalMoment_history_real_le [IsFiniteMeasure μ] {u δ K : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    μ.real {h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      min (μ.real Set.univ) (K * Real.exp (-p)) :=
  dominatedHistory_event_real_le μ (Channel.outputLaw prior u) z hz hK
    (Real.exp_pos _).le hdom (measurableSet_nominalMomentBad_fixed prior u _)
    (nominalMoment_bad_measure_le prior hδ hu p)

theorem nominalMoment_history_lintegral (u D : ℝ) :
    (∫⁻ h, {h | NominalMomentBad prior u (z h) D}.indicator
      (fun _ => (1 : ℝ≥0∞)) h ∂μ) = μ {h | NominalMomentBad prior u (z h) D} :=
  dominatedHistory_event_lintegral μ z hz _ (measurableSet_nominalMomentBad_fixed prior u D)

theorem nominalMoment_history_integral (u D : ℝ) :
    (∫ h, {h | NominalMomentBad prior u (z h) D}.indicator
      (fun _ => (1 : ℝ)) h ∂μ) = μ.real {h | NominalMomentBad prior u (z h) D} :=
  dominatedHistory_event_integral μ z hz _ (measurableSet_nominalMomentBad_fixed prior u D)

theorem nominalMoment_history_indicator_le {u δ K : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    (∫⁻ h, {h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)}.indicator
      (fun _ => (1 : ℝ≥0∞)) h ∂μ) ≤
      min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  rw [nominalMoment_history_lintegral prior μ z hz]
  exact nominalMoment_history_measure_le prior μ z hz hδ hu hK hdom p

theorem nominalMoment_history_source_measure_le {u δ K dstar p : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    μ {h | NominalMomentBad prior u (z h) (16 * (dstar + p))} ≤
      min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  have h := dominatedHistory_event_le_min μ (Channel.outputLaw prior u) z hz
    (ENNReal.ofReal K) (ENNReal.ofReal (Real.exp (-p))) hdom
    (measurableSet_nominalMomentBad_fixed prior u _)
    (nominalMoment_source_bad_measure_le prior hδ hu hd hp)
  rw [← ENNReal.ofReal_mul hK] at h
  exact h

theorem nominalMoment_history_source_real_le [IsFiniteMeasure μ] {u δ K dstar p : ℝ}
    (hδ : 0 < δ) (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    μ.real {h | NominalMomentBad prior u (z h) (16 * (dstar + p))} ≤
      min (μ.real Set.univ) (K * Real.exp (-p)) :=
  dominatedHistory_event_real_le μ (Channel.outputLaw prior u) z hz hK
    (Real.exp_pos _).le hdom (measurableSet_nominalMomentBad_fixed prior u _)
    (nominalMoment_source_bad_measure_le prior hδ hu hd hp)

theorem nominalMoment_history_log_measure_le {u δ B : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2)
    (hdom : μ.map z ≤ ENNReal.ofReal (Real.exp B) • Channel.outputLaw prior u) (p : ℝ) :
    μ {h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      min (μ Set.univ) (ENNReal.ofReal (Real.exp (B - p))) := by
  simpa only [← Real.exp_add, sub_eq_add_neg] using
    nominalMoment_history_measure_le prior μ z hz hδ hu (Real.exp_pos B).le hdom p

/-- A domination premise only on the retained history is sufficient. -/
theorem nominalMoment_history_restrict_measure_le (R : Set H) {u δ K : ℝ}
    (hδ : 0 < δ) (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : (μ.restrict R).map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    μ ({h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ∩ R) ≤
      min ((μ.restrict R) Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  have h := nominalMoment_history_measure_le prior (μ.restrict R) z hz hδ hu hK hdom p
  rw [Measure.restrict_apply
    (measurableSet_nominalMomentBad_history prior (fun _ => u) z (fun _ => _)
      measurable_const hz measurable_const)] at h
  exact h

/-- Restricting may depend on the tested point; no conditional-law assertion enters. -/
theorem nominalMoment_history_restrict_of_domination (R : Set H) {u δ K : ℝ}
    (hδ : 0 < δ) (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    μ ({h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ∩ R) ≤
      min ((μ.restrict R) Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) :=
  nominalMoment_history_restrict_measure_le prior μ z hz R hδ hu hK
    (dominatedHistory_restrict μ (Channel.outputLaw prior u) z hz _ hdom R) p

theorem nominalMoment_history_indicator_real_le [IsFiniteMeasure μ] {u δ K : ℝ}
    (hδ : 0 < δ) (hu : u ≤ -Real.log δ / 2) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) (p : ℝ) :
    (∫ h, {h | NominalMomentBad prior u (z h)
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)}.indicator
      (fun _ => (1 : ℝ)) h ∂μ) ≤ min (μ.real Set.univ) (K * Real.exp (-p)) := by
  rw [nominalMoment_history_integral prior μ z hz]
  exact nominalMoment_history_real_le prior μ z hz hδ hu hK hdom p

theorem nominalMoment_history_source_indicator_le {u δ K dstar p : ℝ}
    (hδ : 0 < δ) (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    (∫⁻ h, {h | NominalMomentBad prior u (z h) (16 * (dstar + p))}.indicator
      (fun _ => (1 : ℝ≥0∞)) h ∂μ) ≤
      min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  rw [nominalMoment_history_lintegral prior μ z hz]
  exact nominalMoment_history_source_measure_le prior μ z hz hδ hu hd hp hK hdom

end SqrtDiffusion.Algorithm.Execution
