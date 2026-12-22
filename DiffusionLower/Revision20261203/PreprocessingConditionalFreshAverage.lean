import Mathlib.MeasureTheory.Measure.Prod

/-! The actual fresh-output average: freeze every saved variable before
drawing the fresh seed. The resulting law is a true pushforward at
that history, rather than the unconditional output law. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {A B Λ X : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Λ] [MeasurableSpace X]

theorem conditional_output_average (ν : Measure A) (fresh : Measure Λ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure fresh]
    (out : A × Λ → X) (hout : Measurable out) (test : A → Set X)
    (hTest : MeasurableSet {p : A × X | p.2 ∈ test p.1}) :
    (∫⁻ s, (fresh.map (fun l => out (s,l))) (test s) ∂ν) =
      (ν.prod fresh) {p : A × Λ | out p ∈ test p.1} := by
  have hG : MeasurableSet {p : A × Λ | out p∈test p.1} :=
    hTest.preimage (measurable_fst.prodMk hout)
  rw [Measure.prod_apply hG]
  apply lintegral_congr
  intro s
  have hS : MeasurableSet (test s) := hTest.preimage (measurable_const.prodMk measurable_id)
  have hOut : Measurable (fun l => out (s,l)) := hout.comp measurable_prodMk_left
  rw [Measure.map_apply hOut hS]
  rfl

theorem true_conditional_average_from_fixed_seeds
    (μ : Measure A) (σ : Measure B) (fresh : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure fresh]
    (out : (A × B) × Λ → X) (hout : Measurable out) (test : A × B → Set X)
    (hTest : MeasurableSet {p : (A × B) × X | p.2 ∈ test p.1})
    (count : (A × B) × Λ → ℝ≥0∞) (hcount : Measurable count)
    (rate blind : ℝ≥0∞)
    (hFixed : ∀ w : B × Λ,
      μ {a | out ((a,w.1),w.2) ∈ test (a,w.1)} ≤
        rate*(∫⁻ a, count ((a,w.1),w.2) ∂μ)+blind) :
    (∫⁻ s, (fresh.map (fun l => out (s,l))) (test s) ∂(μ.prod σ)) ≤
      rate*(∫⁻ p, count p ∂((μ.prod σ).prod fresh))+blind := by
  let assoc : (A × B) × Λ ≃ᵐ A × (B × Λ) := MeasurableEquiv.prodAssoc
  have hMap := (measurePreserving_prodAssoc μ σ fresh).map_eq
  change Measure.map assoc ((μ.prod σ).prod fresh)=μ.prod (σ.prod fresh) at hMap
  let G : Set (A × (B × Λ)) :=
    {p | out (assoc.symm p) ∈ test (p.1,p.2.1)}
  let n : A × (B × Λ) → ℝ≥0∞ := count ∘ assoc.symm
  have hG : MeasurableSet G := by
    let f : A × (B × Λ) → (A × B) × X := fun p => ((p.1,p.2.1),out (assoc.symm p))
    have hf : Measurable f := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (hout.comp assoc.symm.measurable)
    exact hTest.preimage hf
  have hn : Measurable n := hcount.comp assoc.symm.measurable
  have hEqG : ((μ.prod σ).prod fresh) {p | out p∈test p.1} = (μ.prod (σ.prod fresh)) G := by
    rw [← hMap,Measure.map_apply assoc.measurable hG]
    rfl
  have hEqn : (∫⁻ p, count p ∂((μ.prod σ).prod fresh)) =
      ∫⁻ p, n p ∂(μ.prod (σ.prod fresh)) := by
    rw [← hMap,lintegral_map hn assoc.measurable]
    rfl
  rw [conditional_output_average (μ.prod σ) fresh out hout test hTest,hEqG,hEqn,
    Measure.prod_apply_symm hG]
  have hN : Measurable (fun w => ∫⁻ a, n (a,w) ∂μ) :=
    Measurable.lintegral_prod_left' hn
  calc
    _ ≤ ∫⁻ w, rate*(∫⁻ a, n (a,w) ∂μ)+blind ∂(σ.prod fresh) :=
      lintegral_mono hFixed
    _ = _ := by
      have hR : Measurable (fun w => rate*(∫⁻ a, n (a,w) ∂μ)) := measurable_const.mul hN
      rw [lintegral_add_left hR,lintegral_const_mul _ hN,
        lintegral_const, measure_univ, mul_one,← lintegral_prod_symm' _ hn]

end
end DiffusionLower.Revision20261203
