import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Literal zero extensions and backward Bochner averages

The measurable parameter space is arbitrary. Every continuity and integrability
statement below is pointwise in that parameter, before any probability law.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.ProgressiveAverage
open MeasureTheory Set Filter
open scoped Topology
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {a b K : ℝ}

/-- Zero extension retaining the original values at both closed endpoints. -/
def intervalZero (f : Icc a b → Ω → E) (t : ℝ) (ω : Ω) : E :=
  if ht : t ∈ Icc a b then f ⟨t, ht⟩ ω else 0

omit [MeasurableSpace Ω] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[simp] theorem intervalZero_of_mem (f : Icc a b → Ω → E) (t : Icc a b) (ω : Ω) :
    intervalZero f t ω = f t ω := by simp [intervalZero]

omit [MeasurableSpace Ω] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[simp] theorem intervalZero_of_not_mem (f : Icc a b → Ω → E) {t : ℝ}
    (ht : t ∉ Icc a b) (ω : Ω) : intervalZero f t ω = 0 := by simp [intervalZero, ht]

omit [MeasurableSpace Ω] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem intervalZero_norm_le (f : Icc a b → Ω → E) (hK : 0 ≤ K)
    (hf : ∀ t ω, ‖f t ω‖ ≤ K) (t : ℝ) (ω : Ω) : ‖intervalZero f t ω‖ ≤ K := by
  by_cases ht : t ∈ Icc a b
  · simpa [intervalZero, ht] using hf ⟨t, ht⟩ ω
  · simp [intervalZero, ht, hK]

omit [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_intervalZero (f : Icc a b → Ω → E)
    (hf : Measurable (fun p : Icc a b × Ω => f p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => intervalZero f p.1 p.2) := by
  have hsub : Measurable (fun p : {q : ℝ × Ω | q.1 ∈ Icc a b} =>
      f ⟨p.1.1, p.2⟩ p.1.2) :=
    hf.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  simpa only [intervalZero, Set.mem_ofPred_eq] using
    hsub.dite (measurable_const (a := (0 : E))) (measurableSet_Icc.preimage measurable_fst)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_intervalZero (f : Icc a b → Ω → E)
    (hf : Measurable (fun p : Icc a b × Ω => f p.1 p.2))
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖f t ω‖ ≤ K) (ω : Ω) :
    Integrable (fun t : ℝ => intervalZero f t ω) := by
  have hm : Measurable (fun t : ℝ => intervalZero f t ω) :=
    (measurable_intervalZero f hf).comp (measurable_id.prodMk measurable_const)
  have hi : IntegrableOn (fun t : ℝ => intervalZero f t ω) (Icc a b) := by
    apply (integrableOn_const (μ := volume) (C := K) isCompact_Icc.measure_ne_top).mono'
      hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => intervalZero_norm_le f hK hbound t ω
  exact hi.integrable_of_forall_notMem_eq_zero fun t ht => intervalZero_of_not_mem f ht ω

/-- The actual normalized backward integral; positive-window claims are guarded. -/
def backward (δ : ℝ) (g : ℝ → Ω → E) (t : ℝ) (ω : Ω) : E :=
  δ⁻¹ • ∫ u in t - δ..t, g u ω

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem backward_norm_le {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hbound : ∀ t ω, ‖g t ω‖ ≤ K) (t : ℝ) (ω : Ω) : ‖backward δ g t ω‖ ≤ K := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t - δ) (b := t) (fun u _ => hbound u ω)
  rw [show t - (t - δ) = δ by ring, abs_of_pos hδ] at hi
  calc
    ‖backward δ g t ω‖ = δ⁻¹ * ‖∫ u in t - δ..t, g u ω‖ := by
      rw [backward, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    _ ≤ δ⁻¹ * (K * δ) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hδ.le)
    _ = K := by field_simp

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_backward (δ : ℝ) (g : ℝ → Ω → E) (ω : Ω)
    (hg : Integrable (fun u => g u ω)) : Continuous (fun t => backward δ g t ω) := by
  have hp := hg.continuous_primitive (0 : ℝ)
  have he (t : ℝ) : (∫ u in t - δ..t, g u ω) =
      (∫ u in 0..t, g u ω) - ∫ u in 0..t - δ, g u ω := by
    symm
    exact intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable
  simp_rw [backward, he]
  exact (hp.sub (hp.comp (continuous_id.sub continuous_const))).const_smul _

omit [CompleteSpace E] in
theorem measurable_backward {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => backward δ g p.1 p.2) := by
  let S : Set ((ℝ × Ω) × ℝ) := {p | p.1.1 - δ < p.2 ∧ p.2 ≤ p.1.1}
  have hS : MeasurableSet S := by
    exact (measurableSet_lt (measurable_fst.fst.sub_const δ) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hm : Measurable (fun p : (ℝ × Ω) × ℝ => g p.2 p.1.2) :=
    hg.comp (measurable_snd.prodMk measurable_fst.snd)
  have hint := (hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have he (p : ℝ × Ω) : (∫ u, S.indicator (fun q : (ℝ × Ω) × ℝ => g q.2 q.1.2) (p, u)) =
      ∫ u in p.1 - δ..p.1, g u p.2 := by
    rw [intervalIntegral.integral_of_le (sub_le_self _ hδ.le), ← integral_indicator measurableSet_Ioc]
    congr 1
  have hm' : Measurable (fun p : ℝ × Ω => δ⁻¹ •
      ∫ u, S.indicator (fun q : (ℝ × Ω) × ℝ => g q.2 q.1.2) (p, u)) :=
    measurable_const.smul hint.measurable
  simpa only [backward, he] using hm'

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
/-- The left endpoint is zero even when the original endpoint value is nonzero. -/
theorem backward_intervalZero_initial {δ : ℝ} (hδ : 0 < δ)
    (f : Icc a b → Ω → E) (ω : Ω) : backward δ (intervalZero f) a ω = 0 := by
  have hz : (∫ u in a - δ..a, intervalZero f u ω) = 0 := by
    apply intervalIntegral.integral_zero_ae
    have hna : ∀ᵐ u : ℝ, u ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hna] with u hua hu
    rw [uIoc_of_le (sub_le_self a hδ.le)] at hu
    apply intervalZero_of_not_mem
    intro hu'
    exact hua (le_antisymm hu.2 hu'.1)
  rw [backward, hz, smul_zero]

end SqrtDiffusion.Diffusion.ProgressiveAverage
