import SqrtDiffusion.Probability.AbsorbingKernel
import SqrtDiffusion.Probability.AdaptiveHellinger

/-!
# Stopping comparison for absorbing sequential kernels

The first-stop flag is recoverable from the truncated full history. Recording
it is therefore lossless. This identifies the constructed stopped records
with the absorbing-kernel laws for Hellinger comparison and closes the bridge
from finite adaptive composition to the original terminal laws.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}

omit [∀ i, MeasurableSpace (X i)] in
theorem stoppedRecord_truncateAtFirstStop (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool) :
    stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ) =
      (recordFlag (firstStopFlag σ)) ∘ (truncateAtFirstStop a σ) := by
  funext x
  have hb := firstStopFlag_truncateAtFirstStop a σ x
  by_cases hs : firstStopFlag σ x = true
  · simp [stoppedRecord, censorFlagged, recordFlag, Function.comp_apply, hb, hs]
  · have hc := truncateAtFirstStop_eq_self_of_flag_false a σ x hs
    simp [stoppedRecord, censorFlagged, recordFlag, Function.comp_apply, hs, hc]

omit [∀ i, MeasurableSpace (X i)] in
theorem stoppedRecord_firstStop_initial (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j)
    (h : σ ⟨0, Nat.zero_lt_succ n⟩ (frestrictLe₂ (Nat.zero_le n) x) = true) :
    stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ) x =
      (truncateAtFirstStop a σ x, true) := by
  have ht := firstStop_eq_zero_of_initial σ x h
  have hb : firstStopFlag σ x = true := (firstStopFlag_eq_true σ x).mpr (by omega)
  simp [stoppedRecord, censorFlagged, recordFlag, hb]

omit [∀ i, MeasurableSpace (X i)] in
@[simp]
theorem stoppedRecord_firstStop_never (a : ∀ i, X i) (n : ℕ) (x : Π j : Iic n, X j) :
    stoppedRecord (truncateAtFirstStop a (fun _ _ ↦ false))
      (firstStopFlag (fun _ _ ↦ false)) x = (x, false) := by
  simp [stoppedRecord, censorFlagged, recordFlag]

theorem squaredHellinger_stoppedRecord_eq_truncate (P Q : Measure (Π j : Iic n, X j))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i)) :
    squaredHellinger
      (P.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ)))
      (Q.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ))) =
      squaredHellinger (P.map (truncateAtFirstStop a σ)) (Q.map (truncateAtFirstStop a σ)) := by
  have hb := measurableEmbedding_recordFlag _ (measurable_firstStopFlag σ hσ)
  simp only [stoppedRecord_truncateAtFirstStop,
    ← Measure.map_map hb.measurable (measurable_truncateAtFirstStop a σ hσ)]
  exact squaredHellinger_map _ _ hb

theorem squaredHellinger_stoppedRecord_eq_absorbingKernel
    (μ ν : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ∀ i, X i) (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ) :
    squaredHellinger
      ((finiteHistoryLaw μ κ n).map
        (stoppedRecord (truncateAtFirstStop a (prefixDecisions σ n))
          (firstStopFlag (prefixDecisions σ n))))
      ((finiteHistoryLaw ν η n).map
        (stoppedRecord (truncateAtFirstStop a (prefixDecisions σ n))
          (firstStopFlag (prefixDecisions σ n)))) =
      squaredHellinger (finiteHistoryLaw μ (absorbingKernel a σ hσ κ) n)
        (finiteHistoryLaw ν (absorbingKernel a σ hσ η) n) := by
  rw [squaredHellinger_stoppedRecord_eq_truncate _ _ a _ (fun i ↦ hσ i)]
  simp only [finiteHistoryLaw_absorbingKernel]

/-- Full-history Hellinger transfer for the constructed absorbing kernels. -/
theorem squaredHellinger_le_three_absorbingKernel
    (μ ν : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ∀ i, X i) (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ) :
    squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n) ≤
      3 * (finiteHistoryLaw μ κ n).real {x | firstStopFlag (prefixDecisions σ n) x = true} +
      3 * squaredHellinger (finiteHistoryLaw μ (absorbingKernel a σ hσ κ) n)
        (finiteHistoryLaw ν (absorbingKernel a σ hσ η) n) := by
  have h := squaredHellinger_le_three_firstStop (finiteHistoryLaw μ κ n)
    (finiteHistoryLaw ν η n) a (prefixDecisions σ n) (fun i ↦ hσ i)
  simpa only [squaredHellinger_stoppedRecord_eq_absorbingKernel μ ν a σ hσ κ η n] using h

/-- Recorded-history event transfer with the source's explicit constant four. -/
theorem measureReal_le_absorbingKernel
    (μ ν : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ∀ i, X i) (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ)
    (A : Set (Π j : Iic n, X j)) (hA : MeasurableSet A) :
    (finiteHistoryLaw ν η n).real A ≤ 2 * (finiteHistoryLaw μ κ n).real A +
      4 * (finiteHistoryLaw μ κ n).real {x | firstStopFlag (prefixDecisions σ n) x = true} +
      4 * squaredHellinger (finiteHistoryLaw μ (absorbingKernel a σ hσ κ) n)
        (finiteHistoryLaw ν (absorbingKernel a σ hσ η) n) := by
  have h := measureReal_le_stoppedRecord (finiteHistoryLaw μ κ n) (finiteHistoryLaw ν η n)
    (truncateAtFirstStop a (prefixDecisions σ n))
    (measurable_truncateAtFirstStop a _ (fun i ↦ hσ i))
    (firstStopFlag (prefixDecisions σ n))
    (measurable_firstStopFlag _ (fun i ↦ hσ i)) A hA
  simpa only [squaredHellinger_stoppedRecord_eq_absorbingKernel μ ν a σ hσ κ η n] using h

/-- Source terminal-TV stopping bound, with the stopped laws given by absorbing kernels. -/
theorem totalVariationDistance_map_le_absorbingKernel {β : Type*} [MeasurableSpace β]
    (μ ν : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ∀ i, X i) (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ)
    (f : (Π j : Iic n, X j) → β) (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hstop : (finiteHistoryLaw μ κ n).real
      {x | firstStopFlag (prefixDecisions σ n) x = true} ≤ ε₁)
    (hH : squaredHellinger (finiteHistoryLaw μ (absorbingKernel a σ hσ κ) n)
      (finiteHistoryLaw ν (absorbingKernel a σ hσ η) n) ≤ ε₂) :
    totalVariationDistance ((finiteHistoryLaw μ κ n).map f)
      ((finiteHistoryLaw ν η n).map f) ≤ 3 * ε₁ + Real.sqrt ε₂ + 2 * ε₂ := by
  apply totalVariationDistance_map_le_firstStop _ _ a _ (fun i ↦ hσ i) f hf ε₁ ε₂ hstop
  simpa only [squaredHellinger_stoppedRecord_eq_absorbingKernel μ ν a σ hσ κ η n] using hH

/-- Stopped adaptive composition followed by terminal-TV transfer.
The local Hellinger costs are averaged under the first stopped experiment. -/
theorem totalVariationDistance_map_le_absorbingKernel_of_local_cost
    {β : Type*} [MeasurableSpace β] [∀ i, MeasurableSpace.CountablyGenerated (X i)]
    (μ : Measure (Π j : Iic 0, X j)) [IsProbabilityMeasure μ]
    (a : ∀ i, X i) (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ)
    (f : (Π j : Iic n, X j) → β) (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hstop : (finiteHistoryLaw μ κ n).real
      {x | firstStopFlag (prefixDecisions σ n) x = true} ≤ ε₁)
    (hcost : 4 * ∑ i ∈ range n, ∫ x,
      squaredHellinger (absorbingKernel a σ hσ κ i x) (absorbingKernel a σ hσ η i x)
        ∂(finiteHistoryLaw μ (absorbingKernel a σ hσ κ) i) ≤ ε₂) :
    totalVariationDistance ((finiteHistoryLaw μ κ n).map f)
      ((finiteHistoryLaw μ η n).map f) ≤ 3 * ε₁ + Real.sqrt ε₂ + 2 * ε₂ :=
  totalVariationDistance_map_le_absorbingKernel μ μ a σ hσ κ η n f hf ε₁ ε₂ hstop
    ((squaredHellinger_finiteHistoryLaw_le μ (absorbingKernel a σ hσ κ)
      (absorbingKernel a σ hσ η) n).trans hcost)

end SqrtDiffusion
