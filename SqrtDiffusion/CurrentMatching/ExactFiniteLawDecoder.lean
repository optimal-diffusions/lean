import SqrtDiffusion.CurrentMatching.ExactFiniteMeasure
import SqrtDiffusion.CurrentMatching.ExactAmplification
import SqrtDiffusion.CurrentMatching.ExactFourLaw

/-! The amplified finite decoder is a decoder for actual finite product
probability laws, and every common probability law incurs the four-law floor. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting

theorem fixed_repetition_measure_decoder {gap : ℝ} (hgap : 0 < gap) :
    ∃ J : ℕ, 0 < J ∧ ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      (P : Fin 4 → Measure A) [∀ i, IsProbabilityMeasure (P i)],
      (∀ i k, i ≠ k → gap ≤ totalVariationDistance (P i) (P k)) →
      ∃ dec : (Fin J → A) → Fin 4, Measurable dec ∧
        ∀ i, (15:ℝ)/16 ≤ (Measure.pi (fun _ : Fin J => P i)).real (dec ⁻¹' {i}) := by
  obtain ⟨J,hJ,h⟩ := fixed_repetition_of_TV_gap hgap
  refine ⟨J,hJ,?_⟩
  intro A _ _ _ P _ hsep
  let p := fun i a => (P i).real {a}
  let dec := fun z : Fin J → A => decode (fun k => likelihood J (p k) z)
  have hdec : Measurable dec := measurable_of_countable _
  refine ⟨dec,hdec,?_⟩
  intro i
  have herr := h p (fun _ _ => measureReal_nonneg) (fun k => atom_mass_sum (P k))
    (fun j k hjk => by rw [← finite_tv_eq_variation]; exact hsep j k hjk) i
  let μ := Measure.pi (fun _ : Fin J => P i)
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hevent : μ.real (dec ⁻¹' {i})ᶜ ≤ 1/16 := by
    rw [finite_event_mass]
    simpa only [μ,product_atom_mass,Set.mem_compl_iff,Set.mem_preimage,Set.mem_singleton_iff,dec,p] using herr
  have hsplit := measureReal_add_measureReal_compl (μ:=μ) (hdec (measurableSet_singleton i))
  rw [probReal_univ] at hsplit
  linarith

theorem fixed_repetition_common_law_floor {gap : ℝ} (hgap : 0 < gap) :
    ∃ J : ℕ, 0 < J ∧ ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      (P : Fin 4 → Measure A) [∀ i, IsProbabilityMeasure (P i)],
      (∀ i k, i ≠ k → gap ≤ totalVariationDistance (P i) (P k)) →
      ∀ (Q : Measure (Fin J → A)) (hQ : IsProbabilityMeasure Q), let := hQ;
        (11:ℝ)/16 ≤ (∑ i, totalVariationDistance (Measure.pi (fun _ : Fin J => P i)) Q)/4 := by
  obtain ⟨J,hJ,h⟩ := fixed_repetition_measure_decoder hgap
  refine ⟨J,hJ,?_⟩
  intro A _ _ _ P _ hsep Q hQ
  let := hQ
  obtain ⟨dec,hdec,hcorrect⟩ := h P hsep
  exact four_common_law_TV_floor_literal _ Q dec hdec hcorrect

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
