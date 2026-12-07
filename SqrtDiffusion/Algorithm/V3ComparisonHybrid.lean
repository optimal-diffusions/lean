import SqrtDiffusion.Probability.AbsorbingComparison
import SqrtDiffusion.Probability.StoppedMap
import SqrtDiffusion.Probability.TotalVariationDensity
import SqrtDiffusion.Probability.HellingerDistance

/-! # `lem:hybrid-comparison`: comparison of two sequential experiments up to a flag

`top_down_proof.tex`, Section 4.4 (*Proof of the comparison lemma*); `docs/implementation/V3-comparison.md`.

Two sequential laws `𝖯 = finiteHistoryLaw μ κ n` and `𝖰 = finiteHistoryLaw μ η n` of recorded histories
(`κ i, η i : Kernel (history through coordinate i) (coordinate i+1)` are the conditional laws `𝖯_i(· | ℋ_{i-1})`,
`𝖰_i(· | ℋ_{i-1})` of the document; round `0` is the initialization when `μ` is a Dirac mass on a dummy
coordinate, so the initialization difference enters as an ordinary round).  A *flag* is given by decisions
`σ i` on the history through coordinate `i`; it is raised in a history `x` if some `σ i` fires, so it persists and
whether it was raised before round `i` is a function of the history through coordinate `i`
(`firstStopFlag (prefixDecisions σ i)`).  The padding by a common absorbing state of the document is the
element `a : ∀ i, X i` (it is only used inside the proof: the truncation after the flag).

* `ε₁ ≥ 𝖯(flag)`;
* `ε₂ ≥ 𝔼_𝖯 Σ_{i before the flag} 𝖧²(κ_i(ℋ_{i-1}), η_i(ℋ_{i-1}))` (`roundsBeforeFlag`).

Conclusions (as in the document, `eq:hybrid-comparison`): `TV ≤ ε₁ + √(7ε₂)`, `𝖧² ≤ 4ε₁ + 14ε₂`,
`𝖰(A) ≤ 2𝖯(A) + 2ε₁ + 14ε₂`.

The proof follows the document: `𝖱` uses the kernels of `𝖯` before the flag and those of `𝖰` afterwards
(`hybridKernel`).  `𝖯` and `𝖱` agree on histories without the flag (`TV(𝖯,𝖱) ≤ 𝖯(flag)`), and the sequential
Hellinger inequality `Probability.squaredHellinger_finiteHistoryLaw_le_expectation` (constant `4`, unhalved `𝖧²`;
the document's `7` is the constant of [FKQR, Lemma D.2] for the halved normalization) gives
`𝖧²(𝖱,𝖰) ≤ 4ε₂`.  The theorem is therefore proved with the sharper constants `(1, √(4ε₂))`, `(4, 8)`,
`(2, 2, 8)` (`hybrid_comparison_four`) and stated with the document's constants (`hybrid_comparison`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped Classical

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

/-- The histories (through coordinate `n`) on which the flag has been raised. -/
def flagSet (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (n : ℕ) : Set (Π j : Iic n, X j) :=
  {x | firstStopFlag (prefixDecisions σ n) x = true}

theorem measurableSet_flagSet (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (n : ℕ) : MeasurableSet (flagSet σ n) :=
  (measurable_firstStopFlag (prefixDecisions σ n) (fun i ↦ hσ i)) (measurableSet_singleton true)

/-- The contribution of round `i`: its conditional squared Hellinger distance, unless the flag has been raised
by the history through coordinate `i`. -/
def roundTerm (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (i : ℕ) (y : Π j : Iic i, X j) : ℝ :=
  if firstStopFlag (prefixDecisions σ i) y = true then 0 else squaredHellinger (κ i y) (η i y)

/-- `Σ_{i before the flag} 𝖧²(κ_i(ℋ_{i-1}), η_i(ℋ_{i-1}))`: the rounds `i < n` whose history through
coordinate `i` does not carry the flag contribute their conditional squared Hellinger distance. -/
def roundsBeforeFlag (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool)
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] (n : ℕ) (x : Π j : Iic n, X j) : ℝ :=
  ∑ i : Fin n, roundTerm σ κ η i (frestrictLe₂ (Nat.le_of_lt i.isLt) x)

section Hybrid

variable [∀ i, MeasurableSpace.CountablyGenerated (X i)]
    (μ : Measure (Π i : Iic 0, X i)) [IsProbabilityMeasure μ] (a : ∀ i, X i)
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (hσ : ∀ i, Measurable (σ i))
    (κ η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1)))
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]

/-- The kernels of the switched experiment `𝖱`: those of `κ` before the flag, those of `η` afterwards. -/
def hybridKernel (i : ℕ) : Kernel (Π j : Iic i, X j) (X (i + 1)) :=
  Kernel.piecewise (measurableSet_flagSet σ hσ i) (η i) (κ i)

instance hybridKernel_isMarkovKernel (i : ℕ) : IsMarkovKernel (hybridKernel σ hσ κ η i) := by
  unfold hybridKernel
  infer_instance

theorem hybridKernel_apply (i : ℕ) (y : Π j : Iic i, X j) :
    hybridKernel σ hσ κ η i y = if y ∈ flagSet σ i then η i y else κ i y := by
  simp only [hybridKernel, Kernel.piecewise_apply]

include a in
/-- Before the flag the hybrid kernels are those of `κ`; the absorbing versions coincide. -/
theorem absorbingKernel_hybridKernel (i : ℕ) :
    absorbingKernel a σ hσ (hybridKernel σ hσ κ η) i = absorbingKernel a σ hσ κ i := by
  ext y : 1
  rw [absorbingKernel_apply, absorbingKernel_apply]
  by_cases hf : firstStopFlag (prefixDecisions σ i) y = true
  · simp only [hf, ite_true]
  · have hy : y ∉ flagSet σ i := hf
    simp only [hf, ite_false, hybridKernel_apply, hy]

variable (n : ℕ)

include a in
/-- The first and the switched experiment have the same truncated histories. -/
theorem hybrid_map_truncate :
    (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n).map
        (truncateAtFirstStop a (prefixDecisions σ n)) =
      (finiteHistoryLaw μ κ n).map (truncateAtFirstStop a (prefixDecisions σ n)) := by
  rw [← finiteHistoryLaw_absorbingKernel μ a σ hσ (hybridKernel σ hσ κ η) n,
    ← finiteHistoryLaw_absorbingKernel μ a σ hσ κ n]
  congr 1
  funext i
  exact absorbingKernel_hybridKernel a σ hσ κ η i

include a in
/-- `𝖯` and `𝖱` agree on the histories without the flag. -/
theorem hybrid_restrict_noFlag :
    (finiteHistoryLaw μ κ n).restrict (flagSet σ n)ᶜ =
      (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n).restrict (flagSet σ n)ᶜ := by
  have hT := measurable_truncateAtFirstStop a (prefixDecisions σ n) (fun i ↦ hσ i)
  have hs : MeasurableSet (flagSet σ n)ᶜ := (measurableSet_flagSet σ hσ n).compl
  have hfix : ∀ x ∈ (flagSet σ n)ᶜ, truncateAtFirstStop a (prefixDecisions σ n) x = x :=
    fun x hx ↦ truncateAtFirstStop_eq_self_of_flag_false a _ x hx
  have hflag : ∀ x, truncateAtFirstStop a (prefixDecisions σ n) x ∈ (flagSet σ n)ᶜ ↔
      x ∈ (flagSet σ n)ᶜ := by
    intro x
    simp only [flagSet, Set.mem_compl_iff, Set.mem_ofPred_eq, firstStopFlag_truncateAtFirstStop]
  rw [← restrict_map_eq_of_fixed _ _ hT _ hs hfix hflag,
    ← restrict_map_eq_of_fixed (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n) _ hT _ hs hfix hflag,
    hybrid_map_truncate μ a σ hσ κ η n]

include a in
/-- `TV(𝖯, 𝖱) ≤ 𝖯(flag)`. -/
theorem tv_first_hybrid_le :
    totalVariationDistance (finiteHistoryLaw μ κ n)
        (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n) ≤
      (finiteHistoryLaw μ κ n).real (flagSet σ n) := by
  have h := totalVariationDistance_le_compl_of_restrict_eq (finiteHistoryLaw μ κ n)
    (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n) (flagSet σ n)ᶜ
    (measurableSet_flagSet σ hσ n).compl (hybrid_restrict_noFlag μ a σ hσ κ η n)
  simpa only [compl_compl] using h

/-- The round-`i` squared Hellinger term of the switched experiment against `η`, vanishing on the flag. -/
theorem squaredHellinger_hybrid_eq (i : ℕ) (y : Π j : Iic i, X j) :
    squaredHellinger (hybridKernel σ hσ κ η i y) (η i y) =
      if firstStopFlag (prefixDecisions σ i) y = true then 0
      else squaredHellinger (κ i y) (η i y) := by
  by_cases hf : firstStopFlag (prefixDecisions σ i) y = true
  · have hy : y ∈ flagSet σ i := hf
    have hk : hybridKernel σ hσ κ η i y = η i y := by rw [hybridKernel_apply]; simp [hy]
    simp [hk, hf]
  · have hy : y ∉ flagSet σ i := hf
    have hk : hybridKernel σ hσ κ η i y = κ i y := by rw [hybridKernel_apply]; simp [hy]
    simp [hk, hf]

omit [∀ i, MeasurableSpace.CountablyGenerated (X i)] in
theorem roundTerm_nonneg (i : ℕ) (y : Π j : Iic i, X j) : 0 ≤ roundTerm σ κ η i y := by
  unfold roundTerm
  split_ifs
  · exact le_rfl
  · exact squaredHellinger_nonneg _ _

include hσ in
/-- `roundsBeforeFlag` is measurable. -/
theorem measurable_roundsBeforeFlag : Measurable (roundsBeforeFlag σ κ η n) := by
  unfold roundsBeforeFlag
  refine Finset.measurable_sum _ (fun i _ ↦ ?_)
  have hm : Measurable (roundTerm σ κ η i) :=
    Measurable.ite ((measurable_firstStopFlag (prefixDecisions σ i) (fun k ↦ hσ k))
      (measurableSet_singleton true)) measurable_const
      (measurable_squaredHellinger_kernel (κ i) (η i))
  exact hm.comp (measurable_frestrictLe₂ (Nat.le_of_lt i.isLt))

theorem roundsBeforeFlag_nonneg (x : Π j : Iic n, X j) : 0 ≤ roundsBeforeFlag σ κ η n x :=
  Finset.sum_nonneg (fun i _ ↦ roundTerm_nonneg σ κ η i _)

omit [∀ i, MeasurableSpace.CountablyGenerated (X i)] in
theorem roundTerm_truncate (i : ℕ) (y : Π j : Iic i, X j) :
    roundTerm σ κ η i (truncateAtFirstStop a (prefixDecisions σ i) y) = roundTerm σ κ η i y := by
  unfold roundTerm
  by_cases hf : firstStopFlag (prefixDecisions σ i) y = true
  · simp only [firstStopFlag_truncateAtFirstStop, hf, ite_true]
  · have hc := truncateAtFirstStop_eq_self_of_flag_false a (prefixDecisions σ i) y hf
    rw [hc]

include a in
/-- The sum of the rounds before the flag depends only on the truncated history. -/
theorem roundsBeforeFlag_truncate (x : Π j : Iic n, X j) :
    roundsBeforeFlag σ κ η n (truncateAtFirstStop a (prefixDecisions σ n) x) =
      roundsBeforeFlag σ κ η n x := by
  unfold roundsBeforeFlag
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [truncateAtFirstStop_prefix_coherent a σ (Nat.le_of_lt i.isLt) x, roundTerm_truncate]

include a in
/-- The expectation of `roundsBeforeFlag` is the same under `𝖯` and under `𝖱`. -/
theorem integral_roundsBeforeFlag_hybrid :
    ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ (hybridKernel σ hσ κ η) n) =
      ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ κ n) := by
  have hT := measurable_truncateAtFirstStop a (prefixDecisions σ n) (fun i ↦ hσ i)
  have hG := measurable_roundsBeforeFlag σ hσ κ η n
  have key : ∀ ν : Measure (Π j : Iic n, X j),
      ∫ x, roundsBeforeFlag σ κ η n x ∂ν =
        ∫ x, roundsBeforeFlag σ κ η n x ∂(ν.map (truncateAtFirstStop a (prefixDecisions σ n))) := by
    intro ν
    rw [integral_map hT.aemeasurable hG.aestronglyMeasurable]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      (roundsBeforeFlag_truncate a σ κ η n x).symm))
  rw [key (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n), key (finiteHistoryLaw μ κ n),
    hybrid_map_truncate μ a σ hσ κ η n]

include a in
/-- The sequential Hellinger inequality for `𝖱` against `𝖰`: `𝖧²(𝖱, 𝖰) ≤ 4 𝔼_𝖯 Σ_{i before the flag} 𝖧²`. -/
theorem squaredHellinger_hybrid_le :
    squaredHellinger (finiteHistoryLaw μ (hybridKernel σ hσ κ η) n) (finiteHistoryLaw μ η n) ≤
      4 * ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ κ n) := by
  have h := squaredHellinger_finiteHistoryLaw_le_expectation μ (hybridKernel σ hσ κ η) η n
  rw [← integral_roundsBeforeFlag_hybrid μ a σ hσ κ η n]
  refine h.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [roundsBeforeFlag, roundTerm, squaredHellinger_hybrid_eq]

include a hσ in
/-- **`lem:hybrid-comparison` with the sharper constants** `(1, √(4ε₂))`, `(4, 8)`, `(2, 2, 8)`. -/
theorem hybrid_comparison_four (ε₁ ε₂ : ℝ)
    (hε₁ : (finiteHistoryLaw μ κ n).real (flagSet σ n) ≤ ε₁)
    (hε₂ : ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ κ n) ≤ ε₂) :
    totalVariationDistance (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
        ε₁ + Real.sqrt (4 * ε₂) ∧
      squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤ 4 * ε₁ + 8 * ε₂ ∧
      ∀ A : Set (Π j : Iic n, X j), MeasurableSet A →
        (finiteHistoryLaw μ η n).real A ≤ 2 * (finiteHistoryLaw μ κ n).real A + 2 * ε₁ + 8 * ε₂ := by
  set P := finiteHistoryLaw μ κ n with hP
  set R := finiteHistoryLaw μ (hybridKernel σ hσ κ η) n with hR
  set Q := finiteHistoryLaw μ η n with hQ
  have hPR : totalVariationDistance P R ≤ ε₁ := (tv_first_hybrid_le μ a σ hσ κ η n).trans hε₁
  have hRQ : squaredHellinger R Q ≤ 4 * ε₂ :=
    (squaredHellinger_hybrid_le μ a σ hσ κ η n).trans (by linarith)
  have hε₁0 : 0 ≤ ε₁ := (totalVariationDistance_nonneg P R).trans hPR
  refine ⟨?_, ?_, ?_⟩
  · calc totalVariationDistance P Q ≤ totalVariationDistance P R + totalVariationDistance R Q :=
          totalVariationDistance_triangle P R Q
      _ ≤ ε₁ + Real.sqrt (4 * ε₂) :=
          add_le_add hPR ((totalVariationDistance_le_sqrt_squaredHellinger R Q).trans
            (Real.sqrt_le_sqrt hRQ))
  · have hPR2 : squaredHellinger P R ≤ 2 * ε₁ :=
      (squaredHellinger_le_two_mul_totalVariationDistance P R).trans (by linarith)
    have htri := sqrt_squaredHellinger_triangle P R Q
    have h1 := Real.sqrt_nonneg (squaredHellinger P R)
    have h2 := Real.sqrt_nonneg (squaredHellinger R Q)
    have h3 := Real.sq_sqrt (squaredHellinger_nonneg P R)
    have h4 := Real.sq_sqrt (squaredHellinger_nonneg R Q)
    have h5 := Real.sq_sqrt (squaredHellinger_nonneg P Q)
    have h6 : squaredHellinger P Q ≤
        (Real.sqrt (squaredHellinger P R) + Real.sqrt (squaredHellinger R Q)) ^ 2 := by
      rw [← h5]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
    nlinarith [sq_nonneg (Real.sqrt (squaredHellinger P R) - Real.sqrt (squaredHellinger R Q))]
  · intro A hA
    have hRA : R.real A ≤ P.real A + ε₁ := by
      have h := abs_measureReal_sub_le_totalVariationDistance R P A hA
      rw [totalVariationDistance_comm R P] at h
      linarith [le_abs_self (R.real A - P.real A)]
    have hQA := measureReal_le_two_mul_add_two_mul_squaredHellinger R Q A
    linarith

include a hσ in
/-- **`lem:hybrid-comparison`** (`eq:hybrid-comparison`), with the document's constants: for sequential laws
`𝖯 = finiteHistoryLaw μ κ n`, `𝖰 = finiteHistoryLaw μ η n` and a persistent flag with `𝖯(flag) ≤ ε₁` and
`𝔼_𝖯 Σ_{i before the flag} 𝖧² ≤ ε₂`:
`TV(𝖯,𝖰) ≤ ε₁ + √(7ε₂)`, `𝖧²(𝖯,𝖰) ≤ 4ε₁ + 14ε₂`, and `𝖰(A) ≤ 2𝖯(A) + 2ε₁ + 14ε₂` for every recorded event `A`. -/
theorem hybrid_comparison (ε₁ ε₂ : ℝ)
    (hε₁ : (finiteHistoryLaw μ κ n).real (flagSet σ n) ≤ ε₁)
    (hε₂ : ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ κ n) ≤ ε₂) :
    totalVariationDistance (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤
        ε₁ + Real.sqrt (7 * ε₂) ∧
      squaredHellinger (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n) ≤ 4 * ε₁ + 14 * ε₂ ∧
      ∀ A : Set (Π j : Iic n, X j), MeasurableSet A →
        (finiteHistoryLaw μ η n).real A ≤ 2 * (finiteHistoryLaw μ κ n).real A + 2 * ε₁ + 14 * ε₂ := by
  obtain ⟨h1, h2, h3⟩ := hybrid_comparison_four μ a σ hσ κ η n ε₁ ε₂ hε₁ hε₂
  have hε₂0 : 0 ≤ ε₂ :=
    (integral_nonneg (fun x ↦ roundsBeforeFlag_nonneg σ κ η n x)).trans hε₂
  refine ⟨h1.trans ?_, by linarith, fun A hA ↦ ?_⟩
  · linarith [Real.sqrt_le_sqrt (show 4 * ε₂ ≤ 7 * ε₂ by linarith)]
  · have := h3 A hA
    linarith

include a hσ in
/-- The comparison lemma for the terminal output: a measurable function `f` of the recorded history has
`TV(𝖯.map f, 𝖰.map f) ≤ ε₁ + √(7ε₂)`. -/
theorem hybrid_comparison_map {β : Type*} [MeasurableSpace β] (f : (Π j : Iic n, X j) → β)
    (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hε₁ : (finiteHistoryLaw μ κ n).real (flagSet σ n) ≤ ε₁)
    (hε₂ : ∫ x, roundsBeforeFlag σ κ η n x ∂(finiteHistoryLaw μ κ n) ≤ ε₂) :
    totalVariationDistance ((finiteHistoryLaw μ κ n).map f) ((finiteHistoryLaw μ η n).map f) ≤
      ε₁ + Real.sqrt (7 * ε₂) :=
  (totalVariationDistance_map_le _ _ f hf).trans
    (hybrid_comparison μ a σ hσ κ η n ε₁ ε₂ hε₁ hε₂).1

end Hybrid

end SqrtDiffusion.Algorithm.V3Comparison
