import SqrtDiffusion.Algorithm.V3ComparisonRun

/-! # Adaptive exact-transition chains: definitions

The comparison process is the sequential
law `finiteHistoryLaw μ κ n` of recorded histories whose *corrector rounds* replace the corrector sample by an exact
transition of the reverse diffusion and whose other rounds do not move the visited time or state.  We do not realize it
from a single diffusion `Z`; we state the three facts of Lemma `lem:comparison-exact` and of the score accounting in
`thm:main` directly at the level of kernels, from the *Markov structure* below:

* `TransFamily`: the exact transition kernels `Tr t (u, z)` (law of `Z_u` given `Z_t = z`, `t ≤ u`) with the identity
  at `u = t`, the Chapman-Kolmogorov equation and the marginals `q_t Tr_t(u) = q_u`;
* `AdaptiveChain`: the readouts `time i`, `state i` (visited time and state of the history through coordinate `i`,
  `i ≥ 1`), the corrector rounds `Corr i` with their step sizes `len i`, and the fields saying that every round outside
  `Corr` leaves time and state unchanged while a corrector round moves to time `time + len` by the exact transition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {E : Type*} [MeasurableSpace E]

/-- **The exact transition family** of the reverse diffusion on `[u_min, u_max]`: `Tr t (u, z)` is the law of `Z_u`
given `Z_t = z` (`u_min ≤ t ≤ u ≤ u_max`), where `q t` is the marginal law of `Z_t`.  Stated in integral form. -/
structure TransFamily (q : ℝ → Measure E) (uMin uMax : ℝ) where
  Tr : ℝ → Kernel (ℝ × E) E
  markov : ∀ t, IsMarkovKernel (Tr t)
  refl : ∀ t, uMin ≤ t → t ≤ uMax → ∀ z, Tr t (t, z) = Measure.dirac z
  comp : ∀ a b u, uMin ≤ a → a ≤ b → b ≤ u → u ≤ uMax → ∀ (z : E) (f : E → ℝ≥0∞), Measurable f →
    ∫⁻ z', (∫⁻ w, f w ∂Tr b (u, z')) ∂Tr a (b, z) = ∫⁻ w, f w ∂Tr a (u, z)
  marg : ∀ t u, uMin ≤ t → t ≤ u → u ≤ uMax → ∀ f : E → ℝ≥0∞, Measurable f →
    ∫⁻ z, (∫⁻ w, f w ∂Tr t (u, z)) ∂q t = ∫⁻ w, f w ∂q u

attribute [instance] TransFamily.markov

/-- **An adaptive exact-transition chain**: the sequential comparison law `finiteHistoryLaw μ κ n` with the readouts
`time i`, `state i` of the history through coordinate `i ≥ 1` (round `0` is the initialization, which draws the
initial state `state 1 ∼ q_{u_min}`), the corrector rounds `Corr i` with step sizes `len i`, and the Markov structure:
a round outside `Corr i` leaves `(time, state)` unchanged, a round in `Corr i` moves to the time `time i y + len i y`
and its new state has the exact transition law from the old state.  The visited times take values in a countable set
`T` (the starting times of the potential intervals of the grid and `u_max`), so that the transition kernels of the
visited times are measurable functions of the history. -/
structure AdaptiveChain (q : ℝ → Measure E) (uMin uMax : ℝ) (n : ℕ)
    (μ : Measure (Hist X 0)) [IsProbabilityMeasure μ]
    (κ : (i : ℕ) → Kernel (Hist X i) (X (i + 1))) [∀ i, IsMarkovKernel (κ i)] where
  tf : TransFamily q uMin uMax
  T : Set ℝ
  countable_T : T.Countable
  time : (i : ℕ) → Hist X i → ℝ
  state : (i : ℕ) → Hist X i → E
  Corr : (i : ℕ) → Set (Hist X i)
  len : (i : ℕ) → Hist X i → ℝ
  measurable_time : ∀ i, Measurable (time i)
  measurable_state : ∀ i, Measurable (state i)
  measurableSet_Corr : ∀ i, MeasurableSet (Corr i)
  measurable_len : ∀ i, Measurable (len i)
  time_mem : ∀ i y, 1 ≤ i → time i y ∈ T
  time_ge : ∀ i y, 1 ≤ i → uMin ≤ time i y
  time_le : ∀ i y, 1 ≤ i → time i y ≤ uMax
  len_nonneg : ∀ i y, 0 ≤ len i y
  corr_le : ∀ i y, 1 ≤ i → y ∈ Corr i → time i y + len i y ≤ uMax
  Corr_zero : ∀ y, y ∉ Corr 0
  init_time : ∀ᵐ y ∂(finiteHistoryLaw μ κ 1), time 1 y = uMin
  init_law : (finiteHistoryLaw μ κ 1).map (state 1) = q uMin
  idle : ∀ i y, 1 ≤ i → y ∉ Corr i → ∀ᵐ x ∂(κ i y),
    time (i + 1) (historyAppend i y x) = time i y ∧ state (i + 1) (historyAppend i y x) = state i y
  corr_time : ∀ i y, 1 ≤ i → y ∈ Corr i → ∀ᵐ x ∂(κ i y),
    time (i + 1) (historyAppend i y x) = time i y + len i y
  corr_law : ∀ i y, 1 ≤ i → y ∈ Corr i →
    (κ i y).map (fun x => state (i + 1) (historyAppend i y x)) =
      tf.Tr (time i y) (time i y + len i y, state i y)
  final_time : ∀ᵐ y ∂(finiteHistoryLaw μ κ n), time n y = uMax

end SqrtDiffusion.Algorithm.V3Sampler
