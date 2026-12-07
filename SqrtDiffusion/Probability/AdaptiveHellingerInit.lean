import SqrtDiffusion.Probability.AdaptiveHellinger
import SqrtDiffusion.Probability.HellingerContraction

/-! Source-facing finite-history comparison with two initial laws. The comparison
kernels are the supplied total kernels; no substitution of own-law-a.e. versions
on prefixes of the first history law is used. -/

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace SqrtDiffusion

open Probability

private noncomputable def historyPotential {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) : ℝ :=
  ∫ x, singularTriangularDiscrim ((Q.rnDeriv P x).toReal) ∂P

private theorem historyPotential_le_init {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    historyPotential P Q ≤ 4 * squaredHellinger P Q := by
  simpa only [historyPotential, one_mul, singularTriangularDiscrim_one, zero_add] using
    integral_singularTriangularDiscrim_mul_rnDeriv_le P Q 1 zero_le_one

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ ν : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    [∀ n, MeasurableSpace.CountablyGenerated (X n)]

private theorem historyPotential_succ_le (n : ℕ) :
    historyPotential (finiteHistoryLaw μ κ (n + 1)) (finiteHistoryLaw ν η (n + 1)) ≤
      historyPotential (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) +
        4 * ∫ x, squaredHellinger (κ n x) (η n x) ∂(finiteHistoryLaw μ κ n) := by
  let e := MeasurableEquiv.piSingleton (X := X) n
  let : MeasurableSpace.CountablyGenerated (Π i : Ioc n (n + 1), X i) :=
    e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
  let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  unfold historyPotential
  rw [finiteHistoryLaw_succ, finiteHistoryLaw_succ,
    integral_singularTriangularDiscrim_rnDeriv_map _ _
      (MeasurableEquiv.IicProdIoc n.le_succ).measurableEmbedding]
  have h := integral_singularTriangularDiscrim_rnDeriv_compProd_le
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ((κ n).map e) ((η n).map e)
  simpa only [Kernel.map_apply _ e.measurable, squaredHellinger_map _ _ e.measurableEmbedding]
    using h

private theorem historyPotential_le_steps (n : ℕ) :
    historyPotential (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ≤
      4 * squaredHellinger μ ν +
        4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero, range_zero, sum_empty, mul_zero, add_zero]
    exact historyPotential_le_init μ ν
  | succ n ih =>
    have h := historyPotential_succ_le μ ν κ η n
    rw [sum_range_succ]
    linarith

/-- Unequal initialization, with local losses averaged under prefixes of the first experiment.
Kernels are explicit total Markov kernels; no absolute continuity is required. -/
theorem squaredHellinger_finiteHistoryLaw_le_of_different_initializers (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ≤
      4 * squaredHellinger μ ν +
        4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) :=
  (squaredHellinger_le_integral_singularTriangularDiscrim
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n)).trans
    (historyPotential_le_steps μ ν κ η n)

/-- Same bound with a single expectation under the complete first experiment's history. -/
theorem squaredHellinger_finiteHistoryLaw_le_expectation_of_different_initializers (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ≤
      4 * squaredHellinger μ ν +
        4 * ∫ x, ∑ i : Fin n,
          squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
            (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n) := by
  rw [integral_sum_squaredHellinger_prefix]
  exact squaredHellinger_finiteHistoryLaw_le_of_different_initializers μ ν κ η n

/-- Apply the same measurable output projection to both recorded law histories. -/
theorem squaredHellinger_finiteHistoryLaw_map_le_expectation_of_different_initializers (n : ℕ)
    {Y : Type*} [MeasurableSpace Y] (f : (Π i : Iic n, X i) → Y) (hf : Measurable f) :
    squaredHellinger ((finiteHistoryLaw μ κ n).map f) ((finiteHistoryLaw ν η n).map f) ≤
      4 * squaredHellinger μ ν +
        4 * ∫ x, ∑ i : Fin n,
          squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
            (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n) :=
  (squaredHellinger_map_le _ _ f hf).trans
    (squaredHellinger_finiteHistoryLaw_le_expectation_of_different_initializers μ ν κ η n)

end SqrtDiffusion
