import SqrtDiffusion.Probability.FiniteHistory

/-!
# Finite adaptive comparison: absolutely continuous phase

The local error expectation is under each reference history law. Singular
conditional kernels still require a separate regularization argument.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

open Probability

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]

theorem finiteHistoryLaw_absolutelyContinuous
    (hηκ : ∀ n a, η n a ≪ κ n a) (n : ℕ) :
    finiteHistoryLaw μ η n ≪ finiteHistoryLaw μ κ n := by
  induction n with
  | zero => simp only [finiteHistoryLaw_zero]; exact Measure.AbsolutelyContinuous.rfl
  | succ n ih =>
    rw [finiteHistoryLaw_succ, finiteHistoryLaw_succ]
    apply (MeasurableEquiv.IicProdIoc n.le_succ).measurableEmbedding.absolutelyContinuous_map
    apply ih.compProd
    exact Filter.Eventually.of_forall fun a ↦ by
      simp only [Kernel.map_apply _ (MeasurableEquiv.piSingleton n).measurable]
      exact (MeasurableEquiv.piSingleton n).measurableEmbedding.absolutelyContinuous_map (hηκ n a)

variable [∀ n, MeasurableSpace.CountablyGenerated (X n)]

theorem integral_triangularDiscrim_finiteHistoryLaw_succ_le
    (hηκ : ∀ n a, η n a ≪ κ n a) (n : ℕ) :
    (∫ x, triangularDiscrim
      (((finiteHistoryLaw μ η (n + 1)).rnDeriv (finiteHistoryLaw μ κ (n + 1)) x).toReal)
      ∂(finiteHistoryLaw μ κ (n + 1))) ≤
    (∫ x, triangularDiscrim
      (((finiteHistoryLaw μ η n).rnDeriv (finiteHistoryLaw μ κ n) x).toReal)
      ∂(finiteHistoryLaw μ κ n)) +
      4 * ∫ x, squaredHellinger (κ n x) (η n x) ∂(finiteHistoryLaw μ κ n) := by
  let e := MeasurableEquiv.piSingleton (X := X) n
  let : MeasurableSpace.CountablyGenerated (Π i : Ioc n (n + 1), X i) :=
    e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
  let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
  rw [finiteHistoryLaw_succ, finiteHistoryLaw_succ,
    integral_triangularDiscrim_rnDeriv_map _ _
      (MeasurableEquiv.IicProdIoc n.le_succ).measurableEmbedding]
  have h := integral_triangularDiscrim_rnDeriv_compProd_le
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ((κ n).map e) ((η n).map e)
    (fun a ↦ by
      simp only [Kernel.map_apply _ e.measurable]
      exact e.measurableEmbedding.absolutelyContinuous_map (hηκ n a))
  simpa only [Kernel.map_apply _ e.measurable, squaredHellinger_map _ _ e.measurableEmbedding]
    using h

theorem integral_triangularDiscrim_finiteHistoryLaw_le
    (hηκ : ∀ n a, η n a ≪ κ n a) (n : ℕ) :
    (∫ x, triangularDiscrim
      (((finiteHistoryLaw μ η n).rnDeriv (finiteHistoryLaw μ κ n) x).toReal)
      ∂(finiteHistoryLaw μ κ n)) ≤
      4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero, range_zero, sum_empty, mul_zero]
    have heq : (∫ x, triangularDiscrim ((μ.rnDeriv μ x).toReal) ∂μ) = 0 := by
      calc
        _ = ∫ _x, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [μ.rnDeriv_self] with x hx
          simp [hx]
        _ = 0 := by simp
    exact heq.le
  | succ n ih =>
    have h := integral_triangularDiscrim_finiteHistoryLaw_succ_le μ κ η hηκ n
    rw [sum_range_succ]
    linarith

/-- AC finite adaptive comparison, written as the sum of reference-history expectations. -/
theorem squaredHellinger_finiteHistoryLaw_le_of_absolutelyContinuous
    (hηκ : ∀ n a, η n a ≪ κ n a) (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
      4 * ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  exact (squaredHellinger_le_integral_triangularDiscrim
    (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n)
    (finiteHistoryLaw_absolutelyContinuous μ κ η hηκ n)).trans
    (integral_triangularDiscrim_finiteHistoryLaw_le μ κ η hηκ n)

/-- Marginal consistency rewrites the error sum as an expectation under the final reference law. -/
theorem integral_sum_squaredHellinger_prefix (n : ℕ) :
    (∫ x, ∑ i : Fin n,
      squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
        (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n)) =
      ∑ i ∈ range n, ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i) := by
  have hi (i : Fin n) : Integrable (fun x ↦
      squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
        (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))) (finiteHistoryLaw μ κ n) := by
    apply Integrable.of_bound
      ((measurable_squaredHellinger_kernel (κ i) (η i)).comp
        (measurable_frestrictLe₂ (Nat.le_of_lt i.isLt))).aestronglyMeasurable 2
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, abs_of_nonneg (squaredHellinger_nonneg _ _)]
      exact squaredHellinger_le_two _ _
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp_rw [integral_finiteHistoryLaw_prefix μ κ _ _
    (measurable_squaredHellinger_kernel _ _)]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ∫ x, squaredHellinger (κ i x) (η i x) ∂(finiteHistoryLaw μ κ i)) n

/-- The AC-phase source formula, with expectation under the full first-law history. -/
theorem squaredHellinger_finiteHistoryLaw_le_expectation_of_absolutelyContinuous
    (hηκ : ∀ n a, η n a ≪ κ n a) (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
      4 * ∫ x, ∑ i : Fin n,
        squaredHellinger (κ i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
          (η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)) ∂(finiteHistoryLaw μ κ n) := by
  rw [integral_sum_squaredHellinger_prefix]
  exact squaredHellinger_finiteHistoryLaw_le_of_absolutelyContinuous μ κ η hηκ n

end SqrtDiffusion
