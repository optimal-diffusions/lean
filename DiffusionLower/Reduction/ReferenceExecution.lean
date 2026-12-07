import DiffusionLower.Reduction.ReferenceKL
import DiffusionLower.Reduction.ConditionalHellinger

/-!
# Actual stopped reference execution and event-probability losses

The output kernel is the pushforward of the actual private probability seed.
The query charge counts active evaluations on the same admissible reference
execution (the admissible-input specialization is kept separate).
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Algorithm

variable {C Ω Qy R O : Type*}
  [MeasurableSpace C] [MeasurableSpace Ω] [MeasurableSpace Qy]
  [MeasurableSpace R] [MeasurableSpace O]
  (A : Algorithm Ω Qy R O)

def referenceCoupledOutput (μ : Measure Ω) (hid : C → Qy → R) : Kernel C O :=
  (Kernel.id ×ₖ Kernel.const C μ).map (fun p : C × Ω => A.result (hid p.1) p.2)

theorem referenceCoupledOutput_isMarkov (μ : Measure Ω) [IsProbabilityMeasure μ]
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2) :
    IsMarkovKernel (A.referenceCoupledOutput μ hid) := by
  unfold referenceCoupledOutput
  exact Kernel.IsMarkovKernel.map _ (A.measurable_result hhid)

theorem referenceCoupledOutput_apply (μ : Measure Ω) [IsProbabilityMeasure μ]
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2) (c : C) :
    A.referenceCoupledOutput μ hid c = μ.map (A.result (hid c)) := by
  have hf := A.measurable_result hhid
  rw [referenceCoupledOutput, Kernel.map_apply _ hf, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

/-- The common label and actual sampler output law has the original product-seed
recognition mass, with no Markovization of the adaptive algorithm. -/
theorem referenceCoupledOutput_compProd_apply (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure C) [IsProbabilityMeasure ν]
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {G : Set (C × O)} (hG : MeasurableSet G) :
    (ν ⊗ₘ A.referenceCoupledOutput μ hid) G =
      (ν.prod μ) {p : C × Ω | (p.1, A.result (hid p.1) p.2) ∈ G} := by
  let := A.referenceCoupledOutput_isMarkov μ hhid
  have hf := A.measurable_result hhid
  have hpre : MeasurableSet {p : C × Ω | (p.1, A.result (hid p.1) p.2) ∈ G} :=
    hG.preimage (measurable_fst.prodMk hf)
  rw [Measure.compProd_apply hG, Measure.prod_apply hpre]
  apply lintegral_congr
  intro c
  have hc : Measurable (A.result (hid c)) := hf.comp measurable_prodMk_left
  rw [A.referenceCoupledOutput_apply μ hhid,
    Measure.map_apply hc (hG.preimage measurable_prodMk_left)]
  rfl

/-- The exact averaged receiver in Lemma 2.7, charging the reference's actual
count (and valid even as a statement about extended-valued costs). -/
theorem reference_recognition_mass
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ o, ν {c | o ∈ Γ c} ≤ u)
    (hhalt : μ {ω : Ω | A.Halts ref ω}ᶜ = 0) :
    (ν ⊗ₘ A.referenceCoupledOutput μ hid) {p : C × O | p.2 ∈ Γ p.1} ≤
      ρ * A.expectedCount ref μ + u := by
  rw [A.referenceCoupledOutput_compProd_apply μ ν hhid hΓ]
  exact A.reference_output_mass href hhid hW hΓ hagree hρ hu hhalt

end DiffusionLower.Algorithm

namespace DiffusionLower.ConditionalHellinger

open SqrtDiffusion

theorem positive_root_gap_sq_le {a b p r : ℝ}
    (hp : a ≤ p) (hr : r ≤ b) :
    (max 0 (Real.sqrt a - Real.sqrt b)) ^ 2 ≤ (Real.sqrt p - Real.sqrt r) ^ 2 := by
  by_cases hh : Real.sqrt a ≤ Real.sqrt b
  · rw [max_eq_left (sub_nonpos.mpr hh), zero_pow (by decide)]
    exact sq_nonneg _
  · have h0 : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr (le_of_not_ge hh)
    have hle := sub_le_sub (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hr)
    rw [max_eq_right h0]
    exact (sq_le_sq₀ h0 (h0.trans hle)).mpr hle

/-- Corollary 2.8's exact averaged Hellinger calculation, with neither an
absolute-continuity requirement nor a finiteness premise on KL. Its target
law is a genuine probability kernel of the random book. -/
theorem average_positive_root_gap
    {C O : Type*} [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    (ν : Measure C) [IsProbabilityMeasure ν]
    (P Q : Kernel C O) [IsMarkovKernel P] [IsMarkovKernel Q]
    {G : Set (C × O)} (hG : MeasurableSet G) {a b : ℝ}
    (hp : ∀ c, a ≤ (P c).real (Prod.mk c ⁻¹' G))
    (hq : (ν ⊗ₘ Q).real G ≤ b) :
    (max 0 (Real.sqrt a - Real.sqrt b)) ^ 2 ≤
      ∫ c, squaredHellinger (P c) (Q c) ∂ν := by
  have hpa : a ≤ (ν ⊗ₘ P).real G := by
    rw [event_mass_integral ν P hG]
    have hi : Integrable (fun c => (P c).real (Prod.mk c ⁻¹' G)) ν := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact ((Kernel.measurable_kernel_prodMk_left hG).ennreal_toReal).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, Measure.real, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            simpa using (measure_mono (Set.subset_univ (Prod.mk c ⁻¹' G)) :
              P c (Prod.mk c ⁻¹' G) ≤ P c Set.univ))
    simpa using integral_mono (integrable_const a) hi hp
  exact (positive_root_gap_sq_le hpa hq).trans (average_event_root_gap ν P Q hG)

/-- The exact real-budget consequence of the squared positive root gap. -/
theorem budget_of_positive_root_gap {a b ε : ℝ}
    (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hgap : (max 0 (Real.sqrt a - Real.sqrt b)) ^ 2 ≤ ε ^ 2) :
    (max 0 (Real.sqrt a - ε)) ^ 2 ≤ b := by
  have h := (sq_le_sq₀ (le_max_left 0 _) hε).mp hgap
  have hr : Real.sqrt a - ε ≤ Real.sqrt b := by
    have h' := (le_max_right 0 (Real.sqrt a - Real.sqrt b)).trans h
    linarith
  have hs := (sq_le_sq₀ (le_max_left 0 _) (Real.sqrt_nonneg b)).mpr
    (max_le (Real.sqrt_nonneg b) hr)
  exact hs.trans_eq (Real.sq_sqrt hb)

/-- A uniform Hellinger guarantee implies the lower real reference budget.
The positive part handles the case in which the accuracy allows the whole
target event to be missed. -/
theorem budget_of_averaged_root_gap_and_uniform_accuracy
    {C O : Type*} [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    (ν : Measure C) [IsProbabilityMeasure ν]
    (P Q : Kernel C O) [IsMarkovKernel P] [IsMarkovKernel Q]
    {a b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hgap : (max 0 (Real.sqrt a - Real.sqrt b)) ^ 2 ≤
      ∫ c, squaredHellinger (P c) (Q c) ∂ν)
    (hacc : ∀ c, squaredHellinger (P c) (Q c) ≤ ε ^ 2) :
    (max 0 (Real.sqrt a - ε)) ^ 2 ≤ b := by
  apply budget_of_positive_root_gap hb hε (hgap.trans ?_)
  simpa using integral_mono (integrable_squaredHellinger_kernel ν P Q)
    (integrable_const (ε ^ 2)) hacc

end DiffusionLower.ConditionalHellinger
