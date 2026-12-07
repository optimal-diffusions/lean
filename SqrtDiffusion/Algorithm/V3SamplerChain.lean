import SqrtDiffusion.Algorithm.V3SamplerChainDef

/-! # Adaptive exact-transition chains: terminal law, restricted starting states, score accounting

`docs/implementation/V3-sampler.md`.  Kernel-level proofs of `lem:comparison-exact` (the output has the law `q_{u_max}`,
and the unnormalized law of the starting states of any interval that the process reaches is dominated by `q_s`,
`eq:restricted-start`) and of the score accounting along the exact diffusion in the proof of `thm:main` ("The completed
intervals are disjoint, every strength is at least `η`, and `Z_u ∼ q_u`").  They are proved by a one-step
supermartingale argument over the rounds, with no realization of the exact diffusion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {E : Type*} [MeasurableSpace E]
variable {q : ℝ → Measure E} {uMin uMax : ℝ} {n : ℕ}
  {μ : Measure (Hist X 0)} [IsProbabilityMeasure μ]
  {κ : (i : ℕ) → Kernel (Hist X i) (X (i + 1))} [∀ i, IsMarkovKernel (κ i)]

omit [∀ i, MeasurableSpace (X i)] in
theorem historyAppend_restrict {N : ℕ} (k : ℕ) (hk : k + 1 ≤ N) (x : Hist X N) :
    historyAppend k (frestrictLe₂ (Nat.le_of_succ_le hk) x) (x ⟨k + 1, mem_Iic.2 hk⟩) =
      frestrictLe₂ hk x := by
  funext j
  by_cases hj : (j : ℕ) ≤ k
  · have := congrFun (historyAppend_prefix k (frestrictLe₂ (Nat.le_of_succ_le hk) x) (x ⟨k + 1, mem_Iic.2 hk⟩)) ⟨j, mem_Iic.2 hj⟩
    simpa using this
  · have hje : (j : ℕ) = k + 1 := by have := mem_Iic.mp j.2; omega
    have je : j = ⟨k + 1, mem_Iic.mpr le_rfl⟩ := Subtype.ext hje
    subst je
    rw [historyAppend_last]
    rfl

theorem lintegral_law_succ (i : ℕ) (g : Hist X (i + 1) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y', g y' ∂(finiteHistoryLaw μ κ (i + 1)) =
      ∫⁻ y, ∫⁻ x, g (historyAppend i y x) ∂(κ i y) ∂(finiteHistoryLaw μ κ i) := by
  rw [finiteHistoryLaw_succ_historyStep]
  refine (Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable).trans ?_
  refine lintegral_congr fun y => ?_
  rw [historyStep_apply, lintegral_map hg (measurable_historyAppend_left i y)]


/-- A property of every transition `(y, x)` of a Markov chain holds along the history law: if for every round `i` and
history `y`, `P i y x` holds for `κ i y`-almost every `x`, then almost surely for every round `i < n`, `P i` holds at
the prefix `y = x|_i` and the next coordinate.  The measurability hypothesis `hPm` on the set of good transitions
is necessary (for a non-measurable `P`, a graph of full outer measure is a counterexample). -/
theorem ae_step_chain (P : ∀ i, Hist X i → X (i + 1) → Prop)
    (hP : ∀ i y, ∀ᵐ x ∂(κ i y), P i y x)
    (hPm : ∀ i, MeasurableSet {p : Hist X i × X (i + 1) | P i p.1 p.2}) (n : ℕ) :
    ∀ᵐ x ∂(finiteHistoryLaw μ κ n), ∀ (i : ℕ) (hi : i < n),
      P i (frestrictLe₂ hi.le x) (x ⟨i + 1, mem_Iic.2 hi⟩) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun x i hi => absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    have h1 : ∀ᵐ x ∂(finiteHistoryLaw μ κ (n + 1)), ∀ (i : ℕ) (hi : i < n),
        P i (frestrictLe₂ (hi.le.trans n.le_succ) x) (x ⟨i + 1, mem_Iic.2 (by omega)⟩) := by
      have := ae_of_ae_map (measurable_frestrictLe₂ (n.le_succ)).aemeasurable
        (by rw [finiteHistoryLaw_map_frestrictLe₂ μ κ n.le_succ]; exact ih)
      filter_upwards [this] with x hx i hi
      exact hx i hi
    have h2 : ∀ᵐ x ∂(finiteHistoryLaw μ κ (n + 1)),
        P n (frestrictLe₂ n.le_succ x) (x ⟨n + 1, mem_Iic.2 le_rfl⟩) := by
      let g : Hist X (n + 1) → Hist X n × X (n + 1) :=
        fun x => (frestrictLe₂ n.le_succ x, x ⟨n + 1, mem_Iic.2 le_rfl⟩)
      have hg : Measurable g := (measurable_frestrictLe₂ n.le_succ).prodMk (measurable_pi_apply _)
      rw [finiteHistoryLaw_succ_historyStep]
      refine Measure.ae_comp_of_ae_ae (p := fun x => P n (frestrictLe₂ n.le_succ x) (x ⟨n + 1, mem_Iic.2 le_rfl⟩))
        (hg (hPm n)) (Filter.Eventually.of_forall fun y => ?_)
      rw [historyStep_apply]
      refine (ae_map_iff (measurable_historyAppend_left n y).aemeasurable (hg (hPm n))).2 ?_
      filter_upwards [hP n y] with x hx
      simp only [g, historyAppend_prefix, historyAppend_last]
      exact hx
    filter_upwards [h1, h2] with x hx1 hx2 i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact hx1 i h
    · subst h; exact hx2


/-- The family-valued summary: an event `ρ i ⊆ Hist X i` of a round occurs *first* at `i` along a history. -/
def occ (ρ : (i : ℕ) → Set (Hist X i)) (i : ℕ) (y : Hist X i) : Prop :=
  ∃ (j : ℕ) (hj : j < i), 1 ≤ j ∧ frestrictLe₂ hj.le y ∈ ρ j

/-- The first-occurrence event. -/
def firstOcc (ρ : (i : ℕ) → Set (Hist X i)) (i : ℕ) : Set (Hist X i) := {y | y ∈ ρ i ∧ ¬ occ ρ i y}

omit [∀ i, MeasurableSpace (X i)] in
theorem occ_prefix_append (i : ℕ) (y : Hist X i) (x : X (i + 1)) (j : ℕ)
    (hj : j ≤ i) :
    frestrictLe₂ (hj.trans i.le_succ) (historyAppend i y x) = frestrictLe₂ hj y := by
  have := congrArg (frestrictLe₂ (π := X) hj) (historyAppend_prefix i y x)
  exact this

omit [∀ i, MeasurableSpace (X i)] in
/-- A first occurrence is preceded by no occurrence; appending one coordinate. -/
theorem occ_append_iff (ρ : (i : ℕ) → Set (Hist X i)) (i : ℕ) (y : Hist X i) (x : X (i + 1)) :
    occ ρ (i + 1) (historyAppend i y x) ↔ occ ρ i y ∨ (1 ≤ i ∧ y ∈ ρ i) := by
  constructor
  · rintro ⟨j, hj, h1, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · left
      refine ⟨j, h, h1, ?_⟩
      rwa [← occ_prefix_append i y x j h.le]
    · subst h
      right
      refine ⟨h1, ?_⟩
      have := occ_prefix_append j y x j le_rfl
      rw [show frestrictLe₂ (π := X) (le_refl j) y = y from rfl] at this
      rwa [this] at hmem
  · rintro (⟨j, hj, h1, hmem⟩ | ⟨h1, hmem⟩)
    · refine ⟨j, hj.trans i.lt_succ_self, h1, ?_⟩
      rwa [occ_prefix_append i y x j hj.le]
    · refine ⟨i, i.lt_succ_self, h1, ?_⟩
      have := occ_prefix_append i y x i le_rfl
      rw [show frestrictLe₂ (π := X) (le_refl i) y = y from rfl] at this
      rwa [this]

theorem measurableSet_occ (ρ : (i : ℕ) → Set (Hist X i)) (hρ : ∀ i, MeasurableSet (ρ i)) (i : ℕ) :
    MeasurableSet {y : Hist X i | occ ρ i y} := by
  have : {y : Hist X i | occ ρ i y} =
      ⋃ j, ⋃ hj : j < i, ⋃ _ : 1 ≤ j, (frestrictLe₂ hj.le) ⁻¹' ρ j := by
    ext y; simp [occ]
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => MeasurableSet.iUnion fun _ =>
    measurable_frestrictLe₂ hj.le (hρ j)

theorem measurableSet_firstOcc (ρ : (i : ℕ) → Set (Hist X i)) (hρ : ∀ i, MeasurableSet (ρ i)) (i : ℕ) :
    MeasurableSet (firstOcc ρ i) :=
  (hρ i).inter (measurableSet_occ ρ hρ i).compl

namespace AdaptiveChain

variable {q : ℝ → Measure E} {uMin uMax : ℝ} {n : ℕ}
  {μ : Measure (Hist X 0)} [IsProbabilityMeasure μ]
  {κ : (i : ℕ) → Kernel (Hist X i) (X (i + 1))} [∀ i, IsMarkovKernel (κ i)]
variable (C : AdaptiveChain q uMin uMax n μ κ)

/-- `M f s i y = ∫ f dTr_{time_i y}(s, state_i y)`: the conditional expectation of `f(Z_s)` given the history through
coordinate `i` (for `time_i y ≤ s`). -/
def M (f : E → ℝ≥0∞) (s : ℝ) (i : ℕ) (y : Hist X i) : ℝ≥0∞ :=
  ∫⁻ w, f w ∂C.tf.Tr (C.time i y) (s, C.state i y)

/-- `M f s i` restricted to the histories whose visited time is at most `s`. -/
def Ms (f : E → ℝ≥0∞) (s : ℝ) (i : ℕ) : Hist X i → ℝ≥0∞ :=
  {y | C.time i y ≤ s}.indicator (C.M f s i)

/-- Measurability of readouts through the countably-valued visited time: `a ↦ ∫ h(γ a, ·) dTr_{τ a}(γ a)`. -/
theorem measurable_lintegral_Tr {α : Type*} [MeasurableSpace α] (τ : α → ℝ) (hτ : Measurable τ)
    (hτT : ∀ a, τ a ∈ C.T) (γ : α → ℝ × E) (hγ : Measurable γ)
    (h : (ℝ × E) × E → ℝ≥0∞) (hh : Measurable h) :
    Measurable (fun a => ∫⁻ w, h (γ a, w) ∂C.tf.Tr (τ a) (γ a)) := by
  have := C.countable_T.to_subtype
  have key : Measurable (fun p : C.T × (ℝ × E) => ∫⁻ w, h (p.2, w) ∂C.tf.Tr p.1 p.2) :=
    measurable_from_prod_countable_right fun t => Measurable.lintegral_kernel_prod_right' (κ := C.tf.Tr t) hh
  exact key.comp ((hτ.subtype_mk (h := hτT)).prodMk hγ)

theorem measurable_M {f : E → ℝ≥0∞} (hf : Measurable f) (s : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    Measurable (C.M f s i) :=
  C.measurable_lintegral_Tr (C.time i) (C.measurable_time i) (fun y => C.time_mem i y hi)
    (fun y => (s, C.state i y)) (measurable_const.prodMk (C.measurable_state i))
    (fun a => f a.2) (hf.comp measurable_snd)

theorem measurable_Ms {f : E → ℝ≥0∞} (hf : Measurable f) (s : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    Measurable (C.Ms f s i) :=
  (C.measurable_M hf s hi).indicator (measurableSet_le (C.measurable_time i) measurable_const)

theorem Ms_of_le {f : E → ℝ≥0∞} {s : ℝ} {i : ℕ} {y : Hist X i} (h : C.time i y ≤ s) :
    C.Ms f s i y = C.M f s i y :=
  Set.indicator_of_mem (show y ∈ {y | C.time i y ≤ s} from h) _

theorem Ms_of_lt {f : E → ℝ≥0∞} {s : ℝ} {i : ℕ} {y : Hist X i} (h : s < C.time i y) :
    C.Ms f s i y = 0 :=
  Set.indicator_of_notMem (show y ∉ {y | C.time i y ≤ s} from not_le.2 h) _

/-- One step, equality case. -/
theorem one_step_eq {i : ℕ} (hi : 1 ≤ i) (y : Hist X i) {s : ℝ} (_hs0 : uMin ≤ s) (hs1 : s ≤ uMax)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hts : C.time i y ≤ s)
    (hc : y ∉ C.Corr i ∨ C.time i y + C.len i y ≤ s) :
    ∫⁻ x, C.Ms f s (i + 1) (historyAppend i y x) ∂(κ i y) = C.Ms f s i y := by
  rw [C.Ms_of_le hts]
  by_cases hy : y ∈ C.Corr i
  · have hb : C.time i y + C.len i y ≤ s := hc.resolve_left (not_not.2 hy)
    have hσ : Measurable (fun x => C.state (i + 1) (historyAppend i y x)) :=
      (C.measurable_state (i + 1)).comp (measurable_historyAppend_left i y)
    have hg : Measurable (fun z' => ∫⁻ w, f w ∂C.tf.Tr (C.time i y + C.len i y) (s, z')) :=
      (Measurable.lintegral_kernel hf).comp (measurable_const.prodMk measurable_id)
    have h1 : ∀ᵐ x ∂(κ i y), C.Ms f s (i + 1) (historyAppend i y x) =
        (fun z' => ∫⁻ w, f w ∂C.tf.Tr (C.time i y + C.len i y) (s, z'))
          (C.state (i + 1) (historyAppend i y x)) := by
      filter_upwards [C.corr_time i y hi hy] with x hx
      rw [C.Ms_of_le (by rw [hx]; exact hb)]
      simp only [M, hx]
    rw [lintegral_congr_ae h1, ← lintegral_map hg hσ, C.corr_law i y hi hy]
    simp only [M]
    exact C.tf.comp _ _ _ (C.time_ge i y hi) (by linarith [C.len_nonneg i y]) hb hs1 _ f hf
  · have h1 : ∀ᵐ x ∂(κ i y), C.Ms f s (i + 1) (historyAppend i y x) = C.M f s i y := by
      filter_upwards [C.idle i y hi hy] with x hx
      rw [C.Ms_of_le (by rw [hx.1]; exact hts)]
      simp only [M, hx.1, hx.2]
    rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

/-- One step, inequality. -/
theorem one_step_le {i : ℕ} (hi : 1 ≤ i) (y : Hist X i) {s : ℝ} (hs0 : uMin ≤ s) (hs1 : s ≤ uMax)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, C.Ms f s (i + 1) (historyAppend i y x) ∂(κ i y) ≤ C.Ms f s i y := by
  by_cases hts : C.time i y ≤ s
  · by_cases hc : y ∉ C.Corr i ∨ C.time i y + C.len i y ≤ s
    · exact (C.one_step_eq hi y hs0 hs1 hf hts hc).le
    · push Not at hc
      have hy := hc.1
      have h1 : ∀ᵐ x ∂(κ i y), C.Ms f s (i + 1) (historyAppend i y x) = 0 := by
        filter_upwards [C.corr_time i y hi hy] with x hx
        exact C.Ms_of_lt (by rw [hx]; exact hc.2)
      rw [lintegral_congr_ae h1]; simp
  · have hlt : s < C.time i y := not_le.1 hts
    have h1 : ∀ᵐ x ∂(κ i y), C.Ms f s (i + 1) (historyAppend i y x) = 0 := by
      by_cases hy : y ∈ C.Corr i
      · filter_upwards [C.corr_time i y hi hy] with x hx
        exact C.Ms_of_lt (by rw [hx]; linarith [C.len_nonneg i y])
      · filter_upwards [C.idle i y hi hy] with x hx
        exact C.Ms_of_lt (by rw [hx.1]; exact hlt)
    rw [lintegral_congr_ae h1]; simp

/-- Round `1`: `E[M_1] = q_s(f)`. -/
theorem lintegral_M_one {s : ℝ} (hs0 : uMin ≤ s) (hs1 : s ≤ uMax) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, C.M f s 1 y ∂(finiteHistoryLaw μ κ 1) = ∫⁻ w, f w ∂q s := by
  have hG : Measurable (fun z => ∫⁻ w, f w ∂C.tf.Tr uMin (s, z)) :=
    (Measurable.lintegral_kernel hf).comp (measurable_const.prodMk measurable_id)
  have h1 : ∀ᵐ y ∂(finiteHistoryLaw μ κ 1), C.M f s 1 y =
      (fun z => ∫⁻ w, f w ∂C.tf.Tr uMin (s, z)) (C.state 1 y) := by
    filter_upwards [C.init_time] with y hy
    simp only [M, hy]
  rw [lintegral_congr_ae h1, ← lintegral_map hG (C.measurable_state 1), C.init_law]
  exact C.tf.marg uMin s le_rfl hs0 hs1 f hf

/-- The sums of first occurrences. -/
def partialSum (f : E → ℝ≥0∞) (s : ℝ) (ρ : (i : ℕ) → Set (Hist X i)) : (i : ℕ) → Hist X i → ℝ≥0∞
  | 0, _ => 0
  | i + 1, y => partialSum f s ρ i (frestrictLe₂ i.le_succ y) +
      (firstOcc ρ i).indicator (C.M f s i) (frestrictLe₂ i.le_succ y)

/-- The optional-stopping process. -/
def bound (f : E → ℝ≥0∞) (s : ℝ) (ρ : (i : ℕ) → Set (Hist X i)) (i : ℕ) (y : Hist X i) : ℝ≥0∞ :=
  C.partialSum f s ρ i y + {y | ¬ occ ρ i y}.indicator (C.Ms f s i) y

theorem measurable_firstOcc_M {f : E → ℝ≥0∞} (hf : Measurable f) {s : ℝ}
    {ρ : (i : ℕ) → Set (Hist X i)} (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅) (i : ℕ) :
    Measurable ((firstOcc ρ i).indicator (C.M f s i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : firstOcc ρ 0 = ∅ := Set.eq_empty_of_subset_empty (fun y hy => by simpa [hρ0] using hy.1)
    rw [this]; simp [measurable_const]
  · exact (C.measurable_M hf s hi).indicator (measurableSet_firstOcc ρ hρ i)

theorem measurable_partialSum {f : E → ℝ≥0∞} (hf : Measurable f) {s : ℝ}
    {ρ : (i : ℕ) → Set (Hist X i)} (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅) (i : ℕ) :
    Measurable (C.partialSum f s ρ i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact (ih.comp (measurable_frestrictLe₂ i.le_succ)).add
      ((C.measurable_firstOcc_M hf hρ hρ0 i).comp (measurable_frestrictLe₂ i.le_succ))

theorem measurable_bound {f : E → ℝ≥0∞} (hf : Measurable f) {s : ℝ}
    {ρ : (i : ℕ) → Set (Hist X i)} (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅) {i : ℕ} (hi : 1 ≤ i) :
    Measurable (C.bound f s ρ i) :=
  (C.measurable_partialSum hf hρ hρ0 i).add
    ((C.measurable_Ms hf s hi).indicator (measurableSet_occ ρ hρ i).compl)

theorem lintegral_partialSum {f : E → ℝ≥0∞} (hf : Measurable f) {s : ℝ}
    {ρ : (i : ℕ) → Set (Hist X i)} (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅) (n : ℕ) :
    ∫⁻ y, C.partialSum f s ρ n y ∂(finiteHistoryLaw μ κ n) =
      ∑ i ∈ range n, ∫⁻ y, (firstOcc ρ i).indicator (C.M f s i) y ∂(finiteHistoryLaw μ κ i) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hm := finiteHistoryLaw_map_frestrictLe₂ μ κ (n.le_succ)
    have e1 : ∀ g : Hist X n → ℝ≥0∞, Measurable g →
        ∫⁻ y, g (frestrictLe₂ n.le_succ y) ∂(finiteHistoryLaw μ κ (n + 1)) =
          ∫⁻ y, g y ∂(finiteHistoryLaw μ κ n) := fun g hg => by
      rw [← hm, lintegral_map hg (measurable_frestrictLe₂ _)]
    simp only [partialSum]
    have hm1 : Measurable (fun y : Hist X (n + 1) => C.partialSum f s ρ n (frestrictLe₂ n.le_succ y)) :=
      (C.measurable_partialSum hf hρ hρ0 n).comp (measurable_frestrictLe₂ _)
    rw [lintegral_add_left hm1,
      e1 _ (C.measurable_partialSum hf hρ hρ0 n), e1 _ (C.measurable_firstOcc_M hf hρ hρ0 n)]

/-- Pointwise bound of one step of the optional-stopping process. -/
theorem bound_step {f : E → ℝ≥0∞} (hf : Measurable f) {s : ℝ} (hs0 : uMin ≤ s) (hs1 : s ≤ uMax)
    {ρ : (i : ℕ) → Set (Hist X i)}
    (hρt : ∀ i y, y ∈ ρ i → C.time i y ≤ s) {i : ℕ} (hi : 1 ≤ i) (y : Hist X i) :
    ∫⁻ x, C.bound f s ρ (i + 1) (historyAppend i y x) ∂(κ i y) ≤ C.bound f s ρ i y := by
  classical
  have hpS : ∀ x, C.partialSum f s ρ (i + 1) (historyAppend i y x) =
      C.partialSum f s ρ i y + (firstOcc ρ i).indicator (C.M f s i) y := fun x => by
    simp only [partialSum, historyAppend_prefix]
  set c := C.partialSum f s ρ i y + (firstOcc ρ i).indicator (C.M f s i) y with hc
  have hx : ∀ x, C.bound f s ρ (i + 1) (historyAppend i y x) =
      c + (if ¬ (occ ρ i y ∨ y ∈ ρ i) then C.Ms f s (i + 1) (historyAppend i y x) else 0) := by
    intro x
    unfold bound
    rw [hpS]
    congr 1
    have := occ_append_iff ρ i y x
    by_cases h : occ ρ i y ∨ y ∈ ρ i
    · have h' : occ ρ (i + 1) (historyAppend i y x) := this.2 (by tauto)
      simp only [h, not_true_eq_false, ↓reduceIte]
      exact Set.indicator_of_notMem (by simpa using h') _
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have h' : ¬ occ ρ (i + 1) (historyAppend i y x) := fun h'' => h (by
        rcases this.1 h'' with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1.2)
      exact Set.indicator_of_mem (show _ ∈ {y | ¬ occ ρ (i + 1) y} from h') _
  simp_rw [hx]
  have hmeas : Measurable (fun x => if ¬ (occ ρ i y ∨ y ∈ ρ i) then
      C.Ms f s (i + 1) (historyAppend i y x) else 0) := by
    by_cases h : ¬ (occ ρ i y ∨ y ∈ ρ i)
    · simp only [h]
      exact (C.measurable_Ms hf s (by omega)).comp (measurable_historyAppend_left i y)
    · simp only [h, ↓reduceIte]; exact measurable_const
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  unfold bound
  by_cases hflag : ¬ (occ ρ i y ∨ y ∈ ρ i)
  · have h1 : y ∉ ρ i := fun h => hflag (Or.inr h)
    have h2 : ¬ occ ρ i y := fun h => hflag (Or.inl h)
    have hz : (firstOcc ρ i).indicator (C.M f s i) y = 0 :=
      Set.indicator_of_notMem (fun h => h1 h.1) _
    simp only [hflag, not_false_eq_true, ↓reduceIte]
    rw [hc, hz, add_zero, Set.indicator_of_mem (show y ∈ {y | ¬ occ ρ i y} from h2)]
    exact add_le_add_right (C.one_step_le hi y hs0 hs1 hf) _
  · simp only [hflag, ↓reduceIte, lintegral_zero, add_zero]
    by_cases h1 : y ∈ ρ i
    · by_cases h2 : occ ρ i y
      · have hz : (firstOcc ρ i).indicator (C.M f s i) y = 0 :=
          Set.indicator_of_notMem (fun h => h.2 h2) _
        rw [hc, hz]; simp
      · have hm : y ∈ firstOcc ρ i := ⟨h1, h2⟩
        exact le_of_eq (by rw [hc, Set.indicator_of_mem hm,
          Set.indicator_of_mem (show y ∈ {y | ¬ occ ρ i y} from h2), C.Ms_of_le (hρt i y h1)])
    · have h2 : occ ρ i y := by
        by_contra h; exact hflag (by tauto)
      have hz : (firstOcc ρ i).indicator (C.M f s i) y = 0 :=
        Set.indicator_of_notMem (fun h => h1 h.1) _
      rw [hc, hz, Set.indicator_of_notMem (show y ∉ {y | ¬ occ ρ i y} from not_not.2 h2)]

/-- **Terminal law** (first claim of `lem:comparison-exact`): the state after the last round has the law `q_{u_max}`. -/
theorem terminal_law (hn : 1 ≤ n) (humax : uMin ≤ uMax) :
    (finiteHistoryLaw μ κ n).map (C.state n) = q uMax := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  have key : ∀ i, 1 ≤ i → ∫⁻ y, C.M f uMax i y ∂(finiteHistoryLaw μ κ i) = ∫⁻ w, f w ∂q uMax := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact C.lintegral_M_one humax le_rfl hf
    | succ i hi ih =>
      rw [← ih, lintegral_law_succ i _ (C.measurable_M hf uMax (by omega))]
      refine lintegral_congr fun y => ?_
      have := C.one_step_eq hi y humax le_rfl hf (C.time_le i y hi)
        (by by_cases hy : y ∈ C.Corr i
            · exact Or.inr (C.corr_le i y hi hy)
            · exact Or.inl hy)
      have e : ∀ x, C.Ms f uMax (i + 1) (historyAppend i y x) =
          C.M f uMax (i + 1) (historyAppend i y x) := fun x => C.Ms_of_le (C.time_le _ _ (by omega))
      simp_rw [e] at this
      rwa [C.Ms_of_le (C.time_le i y hi)] at this
  rw [lintegral_map hf (C.measurable_state n), ← key n hn]
  refine lintegral_congr_ae ?_
  filter_upwards [C.final_time] with y hy
  simp only [M, hy]
  rw [C.tf.refl uMax humax le_rfl, lintegral_dirac' _ hf]

/-- **Optional stopping bound.**  Let `ρ i` be measurable events of the rounds (empty at `i = 0`) on which the visited
time is at most `s`.  Then the first occurrences of `ρ` along the run satisfy
`∑_i E[1_{first ρ at i} · E[f(Z_s) | history_i]] ≤ q_s(f)`. -/
theorem os_bound (hn : 1 ≤ n) {s : ℝ} (hs0 : uMin ≤ s) (hs1 : s ≤ uMax) {f : E → ℝ≥0∞} (hf : Measurable f)
    (ρ : (i : ℕ) → Set (Hist X i)) (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅)
    (hρt : ∀ i y, y ∈ ρ i → C.time i y ≤ s) :
    ∑ i ∈ range n, ∫⁻ y, (firstOcc ρ i).indicator (C.M f s i) y ∂(finiteHistoryLaw μ κ i) ≤
      ∫⁻ w, f w ∂q s := by
  have key : ∀ i, 1 ≤ i → ∫⁻ y, C.bound f s ρ i y ∂(finiteHistoryLaw μ κ i) ≤ ∫⁻ w, f w ∂q s := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      refine le_of_eq ?_
      rw [← C.lintegral_M_one hs0 hs1 hf]
      refine lintegral_congr_ae ?_
      filter_upwards [C.init_time] with y hy
      have h0 : firstOcc ρ 0 = ∅ :=
        Set.eq_empty_of_subset_empty (fun y hy => by simpa [hρ0] using hy.1)
      have hno : ¬ occ ρ 1 y := by
        rintro ⟨j, hj, h1, -⟩; omega
      unfold bound
      rw [Set.indicator_of_mem (show y ∈ {y | ¬ occ ρ 1 y} from hno), C.Ms_of_le (by rw [hy]; exact hs0)]
      simp [partialSum, h0]
    | succ i hi ih =>
      refine le_trans ?_ ih
      rw [lintegral_law_succ i _ (C.measurable_bound hf hρ hρ0 (by omega))]
      exact lintegral_mono fun y => C.bound_step hf hs0 hs1 hρt hi y
  calc ∑ i ∈ range n, ∫⁻ y, (firstOcc ρ i).indicator (C.M f s i) y ∂(finiteHistoryLaw μ κ i)
      = ∫⁻ y, C.partialSum f s ρ n y ∂(finiteHistoryLaw μ κ n) :=
        (C.lintegral_partialSum hf hρ hρ0 n).symm
    _ ≤ ∫⁻ y, C.bound f s ρ n y ∂(finiteHistoryLaw μ κ n) :=
        lintegral_mono fun y => le_self_add
    _ ≤ _ := key n hn

/-- **`eq:restricted-start`**: the unnormalized law of the starting states of the first occurrences of an event of rounds
on which the visited time is `s` is dominated by `q_s`. -/
theorem restricted_start (hn : 1 ≤ n) {s : ℝ} (hs0 : uMin ≤ s) (hs1 : s ≤ uMax)
    (ρ : (i : ℕ) → Set (Hist X i)) (hρ : ∀ i, MeasurableSet (ρ i)) (hρ0 : ρ 0 = ∅)
    (hρt : ∀ i y, y ∈ ρ i → C.time i y = s) :
    ∑ i ∈ range n, ((finiteHistoryLaw μ κ i).restrict (firstOcc ρ i)).map (C.state i) ≤ q s := by
  refine Measure.le_iff.2 fun A hA => ?_
  have hfA : Measurable (A.indicator (fun _ : E => (1 : ℝ≥0∞))) := measurable_const.indicator hA
  have hos := C.os_bound hn hs0 hs1 hfA ρ hρ hρ0 (fun i y hy => (hρt i y hy).le)
  rw [lintegral_indicator_const hA, one_mul] at hos
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hos
  rw [Measure.map_apply (C.measurable_state i) hA, Measure.restrict_apply (C.measurable_state i hA)]
  have hfo := measurableSet_firstOcc ρ hρ i
  rw [← lintegral_indicator_one ((C.measurable_state i hA).inter hfo)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ firstOcc ρ i
  · rw [Set.indicator_of_mem hy]
    have hr := C.tf.refl s hs0 hs1 (C.state i y)
    have : C.M (A.indicator fun _ : E => (1 : ℝ≥0∞)) s i y = A.indicator (fun _ => 1) (C.state i y) := by
      simp only [M, hρt i y hy.1, hr]
      rw [lintegral_dirac' _ hfA]
    rw [this]
    by_cases hA' : C.state i y ∈ A
    · rw [Set.indicator_of_mem hA', Set.indicator_of_mem (show y ∈ _ ∩ _ from ⟨hA', hy⟩)]; rfl
    · rw [Set.indicator_of_notMem hA', Set.indicator_of_notMem (show y ∉ _ ∩ _ from fun h => hA' h.1)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ _ ∩ _ from fun h => hy h.2)]

/-- The conditional expected score cost of the completed interval `(time_i, time_i + len_i]` of round `i`
along the exact transition from the starting state. -/
def roundCost (φ : ℝ → E → ℝ≥0∞) (i : ℕ) (y : Hist X i) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc (C.time i y) (C.time i y + C.len i y), ∫⁻ w, φ u w ∂C.tf.Tr (C.time i y) (u, C.state i y)

/-- The event that round `i` is a corrector round whose completed interval contains `u`. -/
def rhoU (u : ℝ) (i : ℕ) : Set (Hist X i) :=
  C.Corr i ∩ {y | C.time i y < u ∧ u ≤ C.time i y + C.len i y}

theorem measurableSet_rhoU (u : ℝ) (i : ℕ) : MeasurableSet (C.rhoU u i) :=
  (C.measurableSet_Corr i).inter ((measurableSet_lt (C.measurable_time i) measurable_const).inter
    (measurableSet_le measurable_const ((C.measurable_time i).add (C.measurable_len i))))

theorem rhoU_zero (u : ℝ) : C.rhoU u 0 = ∅ :=
  Set.eq_empty_of_subset_empty fun y hy => C.Corr_zero y hy.1

/-- Almost surely along the chain, no two corrector rounds contain the same time `u` in their completed intervals. -/
theorem ae_not_occ_rhoU (u : ℝ) :
    ∀ᵐ x ∂(finiteHistoryLaw μ κ n), ∀ (i : ℕ) (hi : i ≤ n),
      frestrictLe₂ hi x ∈ C.rhoU u i → ¬ occ (C.rhoU u) i (frestrictLe₂ hi x) := by
  let P : ∀ i, Hist X i → X (i + 1) → Prop := fun i y x' =>
    1 ≤ i → C.time i y ≤ C.time (i + 1) (historyAppend i y x') ∧
      (y ∈ C.Corr i → C.time (i + 1) (historyAppend i y x') = C.time i y + C.len i y)
  have hP : ∀ i y, ∀ᵐ x ∂(κ i y), P i y x := by
    intro i y
    by_cases hi : 1 ≤ i
    · by_cases hy : y ∈ C.Corr i
      · filter_upwards [C.corr_time i y hi hy] with x hx
        refine fun _ => ⟨?_, fun _ => hx⟩
        rw [hx]; linarith [C.len_nonneg i y]
      · filter_upwards [C.idle i y hi hy] with x hx
        exact fun _ => ⟨hx.1.ge, fun h => absurd h hy⟩
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hPm : ∀ i, MeasurableSet {p : Hist X i × X (i + 1) | P i p.1 p.2} := by
    intro i
    by_cases hi : 1 ≤ i
    · have hT : Measurable (fun p : Hist X i × X (i + 1) => C.time (i + 1) (historyAppend i p.1 p.2)) :=
        (C.measurable_time (i + 1)).comp (measurable_historyAppend i)
      have hT0 : Measurable (fun p : Hist X i × X (i + 1) => C.time i p.1) :=
        (C.measurable_time i).comp measurable_fst
      have hL0 : Measurable (fun p : Hist X i × X (i + 1) => C.len i p.1) :=
        (C.measurable_len i).comp measurable_fst
      have h1 := measurableSet_le hT0 hT
      have h2 : MeasurableSet ((Prod.fst ⁻¹' C.Corr i : Set (Hist X i × X (i + 1)))ᶜ) :=
        (measurable_fst (C.measurableSet_Corr i)).compl
      have h3 := measurableSet_eq_fun hT (hT0.add hL0)
      have : {p : Hist X i × X (i + 1) | P i p.1 p.2} =
          {p | C.time i p.1 ≤ C.time (i + 1) (historyAppend i p.1 p.2)} ∩
            ((Prod.fst ⁻¹' C.Corr i)ᶜ ∪
              {p | C.time (i + 1) (historyAppend i p.1 p.2) = C.time i p.1 + C.len i p.1}) := by
        ext p
        by_cases hc : p.1 ∈ C.Corr i <;> simp [P, hi, hc]
      rw [this]
      exact h1.inter (h2.union h3)
    · have : {p : Hist X i × X (i + 1) | P i p.1 p.2} = Set.univ := by
        ext p; simp [P, hi]
      rw [this]; exact MeasurableSet.univ
  filter_upwards [ae_step_chain P hP hPm n] with x hx
  -- monotonicity and corrector time along `x`
  have hmono : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k →
      C.time k (frestrictLe₂ (Nat.le_of_succ_le hk) x) ≤ C.time (k + 1) (frestrictLe₂ hk x) ∧
      (frestrictLe₂ (Nat.le_of_succ_le hk) x ∈ C.Corr k →
        C.time (k + 1) (frestrictLe₂ hk x) =
          C.time k (frestrictLe₂ (Nat.le_of_succ_le hk) x) + C.len k (frestrictLe₂ (Nat.le_of_succ_le hk) x)) := by
    intro k hk h1
    have := hx k hk h1
    rwa [historyAppend_restrict k hk x] at this
  have hchain : ∀ (d k : ℕ) (hk : k + d ≤ n), 1 ≤ k →
      C.time k (frestrictLe₂ (le_trans (Nat.le_add_right k d) hk) x) ≤ C.time (k + d) (frestrictLe₂ hk x) := by
    intro d
    induction d with
    | zero => intro k hk h1; exact le_refl _
    | succ d ih =>
      intro k hk h1
      refine le_trans (ih k (by omega) h1) ?_
      exact (hmono (k + d) hk (by omega)).1
  intro i hi hmem hocc
  obtain ⟨j, hj, h1, hjm⟩ := hocc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  subst hd
  have hjn : j + 1 ≤ n := le_trans (Nat.le_add_right _ d) hi
  have hjm' : frestrictLe₂ (hj.le.trans hi) x ∈ C.rhoU u j := hjm
  have e1 := (hmono j hjn h1).2 hjm'.1
  have e2 := hchain d (j + 1) hi (by omega)
  have e3 := hjm'.2.2
  have e4 := hmem.2.1
  linarith

/-- Along `law_i` (`i ≤ n`), almost every history in `rhoU u i` has no earlier occurrence. -/
theorem ae_not_occ_rhoU_law (u : ℝ) {i : ℕ} (hi : i ≤ n) :
    ∀ᵐ y ∂(finiteHistoryLaw μ κ i), y ∈ C.rhoU u i → ¬ occ (C.rhoU u) i y := by
  have hset : MeasurableSet {y : Hist X i | y ∈ C.rhoU u i → ¬ occ (C.rhoU u) i y} := by
    have : {y : Hist X i | y ∈ C.rhoU u i → ¬ occ (C.rhoU u) i y} =
        (C.rhoU u i)ᶜ ∪ {y | occ (C.rhoU u) i y}ᶜ := by
      ext y; simp [imp_iff_not_or]
    rw [this]
    exact (C.measurableSet_rhoU u i).compl.union (measurableSet_occ _ (C.measurableSet_rhoU u) i).compl
  rw [← finiteHistoryLaw_map_frestrictLe₂ μ κ hi, ae_map_iff (measurable_frestrictLe₂ hi).aemeasurable hset]
  filter_upwards [C.ae_not_occ_rhoU u] with x hx using hx i hi

/-- The cost of the completed interval of the corrector round `i` is a measurable function of the history. -/
theorem measurable_corrCost (humax : uMin ≤ uMax) (φ : ℝ → E → ℝ≥0∞)
    (hφ : Measurable (Function.uncurry φ)) (i : ℕ) :
    Measurable (fun y : Hist X i => (C.Corr i).indicator (C.roundCost φ i) y) := by
  have _ := humax
  set U := Set.Ioc uMin uMax with hU
  have hUm : MeasurableSet U := measurableSet_Ioc
  let ψ : ∀ i, ℝ × Hist X i → ℝ≥0∞ := fun i (p : ℝ × Hist X i) =>
    ∫⁻ w, φ p.1 w ∂C.tf.Tr (C.time i p.2) (p.1, C.state i p.2)
  let S : ∀ i, Set (ℝ × Hist X i) := fun i =>
    {p : ℝ × Hist X i | p.2 ∈ C.Corr i ∧ C.time i p.2 < p.1 ∧ p.1 ≤ C.time i p.2 + C.len i p.2}
  let G : ∀ i, ℝ × Hist X i → ℝ≥0∞ := fun i => (S i).indicator (ψ i)
  have hψ : ∀ i, 1 ≤ i → Measurable (ψ i) := fun i hi =>
    C.measurable_lintegral_Tr (α := ℝ × Hist X i) (fun p => C.time i p.2)
      ((C.measurable_time i).comp measurable_snd)
      (fun p => C.time_mem i p.2 hi) (fun p => (p.1, C.state i p.2))
      (measurable_fst.prodMk ((C.measurable_state i).comp measurable_snd))
      (fun a : (ℝ × E) × E => φ a.1.1 a.2) (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hS : ∀ i, MeasurableSet (S i) := fun i =>
    (measurable_snd (C.measurableSet_Corr i)).inter
      ((measurableSet_lt ((C.measurable_time i).comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst
          (((C.measurable_time i).comp measurable_snd).add ((C.measurable_len i).comp measurable_snd))))
  have hG : ∀ i, Measurable (G i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : G 0 = fun _ => 0 := by
        funext p
        exact Set.indicator_of_notMem (fun h => C.Corr_zero _ h.1) _
      rw [this]; exact measurable_const
    · exact (hψ i hi).indicator (hS i)
  -- the integrand of round `i` as an integral over `u`
  have hpt : ∀ i y, (C.Corr i).indicator (C.roundCost φ i) y = ∫⁻ u in U, G i (u, y) := by
    intro i y
    by_cases hy : y ∈ C.Corr i
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (fun h => by subst h; exact C.Corr_zero y hy)
      have hsub : Set.Ioc (C.time i y) (C.time i y + C.len i y) ⊆ U :=
        Set.Ioc_subset_Ioc (C.time_ge i y hi1) (C.corr_le i y hi1 hy)
      have hG' : ∀ u, G i (u, y) = (Set.Ioc (C.time i y) (C.time i y + C.len i y)).indicator
          (fun u => ψ i (u, y)) u := by
        intro u
        by_cases hu : u ∈ Set.Ioc (C.time i y) (C.time i y + C.len i y)
        · rw [Set.indicator_of_mem hu]
          exact Set.indicator_of_mem (show (u, y) ∈ S i from ⟨hy, hu.1, hu.2⟩) _
        · rw [Set.indicator_of_notMem hu]
          exact Set.indicator_of_notMem (fun h => hu ⟨h.2.1, h.2.2⟩) _
      simp_rw [hG']
      rw [Set.indicator_of_mem hy, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub]
      rfl
    · rw [Set.indicator_of_notMem hy]
      have : ∀ u, G i (u, y) = 0 := fun u => Set.indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  have : (fun y : Hist X i => (C.Corr i).indicator (C.roundCost φ i) y) = fun y => ∫⁻ u in U, G i (u, y) :=
    funext (hpt i)
  rw [this]
  exact (hG i).lintegral_prod_left'

/-- **The score accounting** of the proof of `thm:main`: the expected sum over corrector rounds of the conditional
costs along the exact transition is at most `∫_{u_min}^{u_max} E_{q_u} φ_u du`. -/
theorem score_accounting (hn : 1 ≤ n) (humax : uMin ≤ uMax) (φ : ℝ → E → ℝ≥0∞)
    (hφ : Measurable (Function.uncurry φ)) :
    ∑ i ∈ range n, ∫⁻ y, (C.Corr i).indicator (C.roundCost φ i) y ∂(finiteHistoryLaw μ κ i) ≤
      ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ w, φ u w ∂q u := by
  have _ := humax
  set U := Set.Ioc uMin uMax with hU
  have hUm : MeasurableSet U := measurableSet_Ioc
  let ψ : ∀ i, ℝ × Hist X i → ℝ≥0∞ := fun i (p : ℝ × Hist X i) =>
    ∫⁻ w, φ p.1 w ∂C.tf.Tr (C.time i p.2) (p.1, C.state i p.2)
  let S : ∀ i, Set (ℝ × Hist X i) := fun i =>
    {p : ℝ × Hist X i | p.2 ∈ C.Corr i ∧ C.time i p.2 < p.1 ∧ p.1 ≤ C.time i p.2 + C.len i p.2}
  let G : ∀ i, ℝ × Hist X i → ℝ≥0∞ := fun i => (S i).indicator (ψ i)
  have hψ : ∀ i, 1 ≤ i → Measurable (ψ i) := fun i hi =>
    C.measurable_lintegral_Tr (α := ℝ × Hist X i) (fun p => C.time i p.2)
      ((C.measurable_time i).comp measurable_snd)
      (fun p => C.time_mem i p.2 hi) (fun p => (p.1, C.state i p.2))
      (measurable_fst.prodMk ((C.measurable_state i).comp measurable_snd))
      (fun a : (ℝ × E) × E => φ a.1.1 a.2) (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hS : ∀ i, MeasurableSet (S i) := fun i =>
    (measurable_snd (C.measurableSet_Corr i)).inter
      ((measurableSet_lt ((C.measurable_time i).comp measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst
          (((C.measurable_time i).comp measurable_snd).add ((C.measurable_len i).comp measurable_snd))))
  have hG : ∀ i, Measurable (G i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : G 0 = fun _ => 0 := by
        funext p
        exact Set.indicator_of_notMem (fun h => C.Corr_zero _ h.1) _
      rw [this]; exact measurable_const
    · exact (hψ i hi).indicator (hS i)
  -- the integrand of round `i` as an integral over `u`
  have hpt : ∀ i y, (C.Corr i).indicator (C.roundCost φ i) y = ∫⁻ u in U, G i (u, y) := by
    intro i y
    by_cases hy : y ∈ C.Corr i
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (fun h => by subst h; exact C.Corr_zero y hy)
      have hsub : Set.Ioc (C.time i y) (C.time i y + C.len i y) ⊆ U :=
        Set.Ioc_subset_Ioc (C.time_ge i y hi1) (C.corr_le i y hi1 hy)
      have hG' : ∀ u, G i (u, y) = (Set.Ioc (C.time i y) (C.time i y + C.len i y)).indicator
          (fun u => ψ i (u, y)) u := by
        intro u
        by_cases hu : u ∈ Set.Ioc (C.time i y) (C.time i y + C.len i y)
        · rw [Set.indicator_of_mem hu]
          exact Set.indicator_of_mem (show (u, y) ∈ S i from ⟨hy, hu.1, hu.2⟩) _
        · rw [Set.indicator_of_notMem hu]
          exact Set.indicator_of_notMem (fun h => hu ⟨h.2.1, h.2.2⟩) _
      simp_rw [hG']
      rw [Set.indicator_of_mem hy, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 hsub]
      rfl
    · rw [Set.indicator_of_notMem hy]
      have : ∀ u, G i (u, y) = 0 := fun u => Set.indicator_of_notMem (fun h => hy h.1) _
      simp [this]
  have hterm : ∀ i, ∫⁻ y, (C.Corr i).indicator (C.roundCost φ i) y ∂(finiteHistoryLaw μ κ i) =
      ∫⁻ u in U, ∫⁻ y, G i (u, y) ∂(finiteHistoryLaw μ κ i) := by
    intro i
    simp_rw [hpt i]
    exact lintegral_lintegral_swap (f := fun y u => G i (u, y)) ((hG i).comp measurable_swap).aemeasurable
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ (fun i _ => (hG i).lintegral_prod_right')]
  refine setLIntegral_mono' hUm fun u hu => ?_
  have hfu : Measurable (φ u) := hφ.comp (measurable_const.prodMk measurable_id)
  have hρ0 : C.rhoU u 0 = ∅ := C.rhoU_zero u
  have hρt : ∀ i y, y ∈ C.rhoU u i → C.time i y ≤ u := fun i y hy => hy.2.1.le
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (C.os_bound hn hu.1.le hu.2 hfu (C.rhoU u) (C.measurableSet_rhoU u) hρ0 hρt)
  refine lintegral_congr_ae ?_
  filter_upwards [C.ae_not_occ_rhoU_law u (Finset.mem_range.1 hi).le] with y hy
  by_cases hyr : y ∈ C.rhoU u i
  · have hfo : y ∈ firstOcc (C.rhoU u) i := ⟨hyr, hy hyr⟩
    rw [Set.indicator_of_mem hfo]
    exact Set.indicator_of_mem (show (u, y) ∈ S i from hyr) _
  · rw [Set.indicator_of_notMem (fun h => hyr h.1)]
    exact Set.indicator_of_notMem (fun h => hyr ⟨h.1, h.2.1, h.2.2⟩) _

end AdaptiveChain

end SqrtDiffusion.Algorithm.V3Sampler
