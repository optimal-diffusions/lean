import SqrtDiffusion.Algorithm.V3ComparisonRun

/-! # The score error accounted along the exact diffusion (proof of `thm:main`, "The local errors are small")

`top_down_proof.tex`, Section 4.3: *given the history up to a corrector call at `(s, Z_s)`, the future of `Z` is the
exact transition from `Z_s`, so `𝔼_exact` in `eq:local-error` is a conditional expectation along `Z`.  The completed
intervals are disjoint, every strength is at least `η`, and `Z_u ∼ q_u`*, hence the integrated score cost is at most
`∫ 𝔼_{q_u} φ_u du`.

`ComparisonRun.Markov` is the Markov property of the exact diffusion `Z` with respect to the recorded history:
`Ktrans (s, u, z)` is the law of `Z_u` given `Z_s = z`, and for every set `B` of histories after `i` rounds on which
the visited time is at most `u`, `𝔼[1_B(H_i) f(Z_u)] = 𝔼[1_B(H_i) (Ktrans(time_i, u, state_i) f)]`.

`score_accounting`: with the corrector rounds `Corr i`, their step sizes `len i` (the completed interval
`(time_i, time_i + len_i]` is determined by the history before the corrector draws; successive visited times are
non-decreasing and `time_i + len_i ≤ time_{i+1}` on corrector rounds, so the completed intervals are disjoint) and a
non-negative cost `φ_u(z)`, the expected sum over corrector rounds of the conditional expected cost
`roundCost` along the exact transition is at most `∫_{u_min}^{u_max} ∫ φ_u dq_u du`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

namespace ComparisonRun

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ → Measure E} {uMin uMax : ℝ}
    {μ : Measure (Π i : Iic 0, X i)} {η : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
    [∀ i, IsMarkovKernel (η i)] {n : ℕ} [IsProbabilityMeasure μ]

/-- The history through round `i` read off the realization. -/
def pre (R : ComparisonRun P q uMin uMax μ η n) (i : ℕ) (hi : i ≤ n) (ω : Ω) : Π j : Iic i, X j :=
  frestrictLe₂ hi (R.H ω)

theorem measurable_pre (R : ComparisonRun P q uMin uMax μ η n) (i : ℕ) (hi : i ≤ n) :
    Measurable (R.pre i hi) :=
  (measurable_frestrictLe₂ hi).comp R.measurable_H

/-- **The Markov property of the exact diffusion** along the recorded history. -/
structure Markov (R : ComparisonRun P q uMin uMax μ η n) where
  Ktrans : Kernel (ℝ × ℝ × E) E
  isMarkov : IsMarkovKernel Ktrans
  markov : ∀ (i : ℕ) (hi : i ≤ n), 1 ≤ i → ∀ (u : ℝ) (B : Set (Π j : Iic i, X j)), MeasurableSet B →
    (∀ y ∈ B, R.time i y ≤ u) → ∀ f : E → ℝ≥0∞, Measurable f →
    ∫⁻ ω in R.pre i hi ⁻¹' B, f (R.Z u ω) ∂P =
      ∫⁻ ω in R.pre i hi ⁻¹' B,
        (∫⁻ z, f z ∂Ktrans (R.time i (R.pre i hi ω), u, R.state i (R.pre i hi ω))) ∂P

variable (R : ComparisonRun P q uMin uMax μ η n)

/-- The conditional expected score cost of the completed interval `(time_i, time_i + len_i]` of round `i`,
along the exact transition from the starting state: `∫_I ∫ φ_u dKtrans(time_i, u, state_i) du`. -/
def roundCost (K : R.Markov) (len : (i : ℕ) → (Π j : Iic i, X j) → ℝ) (φ : ℝ → E → ℝ≥0∞)
    (i : ℕ) (y : Π j : Iic i, X j) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioc (R.time i y) (R.time i y + len i y),
    ∫⁻ z, φ u z ∂K.Ktrans (R.time i y, u, R.state i y)

/-- The set of `(u, ω)` for which `u` lies in the completed interval of the corrector round `i`. -/
def intervalSet (Corr : (i : ℕ) → Set (Π j : Iic i, X j)) (len : (i : ℕ) → (Π j : Iic i, X j) → ℝ)
    (i : ℕ) (hi : i ≤ n) : Set (ℝ × Ω) :=
  {p | R.pre i hi p.2 ∈ Corr i ∧ R.time i (R.pre i hi p.2) < p.1 ∧
    p.1 ≤ R.time i (R.pre i hi p.2) + len i (R.pre i hi p.2)}

theorem intervalSet_slice (Corr : (i : ℕ) → Set (Π j : Iic i, X j))
    (len : (i : ℕ) → (Π j : Iic i, X j) → ℝ) (i : ℕ) (hi : i ≤ n) (u : ℝ) :
    {ω | (u, ω) ∈ R.intervalSet Corr len i hi} =
      R.pre i hi ⁻¹' {y | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y} := by
  ext ω
  rfl

section Accounting

variable (K : R.Markov) (Corr : (i : ℕ) → Set (Π j : Iic i, X j))
  (hCorr : ∀ i, MeasurableSet (Corr i)) (len : (i : ℕ) → (Π j : Iic i, X j) → ℝ)
  (hlen : ∀ i, Measurable (len i)) (φ : ℝ → E → ℝ≥0∞) (hφ : Measurable (Function.uncurry φ))

include hCorr hlen in
theorem measurableSet_intervalSet (i : ℕ) (hi : i ≤ n) :
    MeasurableSet (R.intervalSet Corr len i hi) := by
  have hT : Measurable (fun p : ℝ × Ω => R.time i (R.pre i hi p.2)) :=
    ((R.measurable_time i).comp (R.measurable_pre i hi)).comp measurable_snd
  have hL : Measurable (fun p : ℝ × Ω => len i (R.pre i hi p.2)) :=
    ((hlen i).comp (R.measurable_pre i hi)).comp measurable_snd
  refine (((R.measurable_pre i hi).comp measurable_snd) (hCorr i)).inter
    ((measurableSet_lt hT measurable_fst).inter (measurableSet_le measurable_fst (hT.add hL)))

include hCorr hlen hφ in
/-- One round: the Markov property integrated over time. -/
theorem lintegral_intervalSet_markov (i : ℕ) (hi : i ≤ n)
    (hcorr : 1 ≤ i ∨ ∀ y : Hist X i, y ∉ Corr i) :
    ∫⁻ ω, ∫⁻ u, (R.intervalSet Corr len i hi).indicator
        (fun p => φ p.1 (R.Z p.1 p.2)) (u, ω) ∂volume ∂P =
      ∫⁻ ω, ∫⁻ u, (R.intervalSet Corr len i hi).indicator
        (fun p => ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i hi p.2), p.1, R.state i (R.pre i hi p.2)))
          (u, ω) ∂volume ∂P := by
  have := K.isMarkov
  have hS := R.measurableSet_intervalSet Corr hCorr len hlen i hi
  have hZ : Measurable (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) :=
    hφ.comp (measurable_fst.prodMk R.measurable_Z)
  have hK : Measurable (fun p : ℝ × Ω =>
      ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i hi p.2), p.1, R.state i (R.pre i hi p.2))) := by
    have hk : Measurable (fun a : ℝ × ℝ × E => ∫⁻ z, φ a.2.1 z ∂K.Ktrans a) :=
      Measurable.lintegral_kernel_prod_right' (κ := K.Ktrans)
        (f := fun p : (ℝ × ℝ × E) × E => φ p.1.2.1 p.2)
        (hφ.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact hk.comp (((((R.measurable_time i).comp (R.measurable_pre i hi)).comp measurable_snd).prodMk
      (measurable_fst.prodMk
        (((R.measurable_state i).comp (R.measurable_pre i hi)).comp measurable_snd))))
  rw [lintegral_lintegral_swap (f := fun ω u => (R.intervalSet Corr len i hi).indicator
      (fun p => φ p.1 (R.Z p.1 p.2)) (u, ω))
      ((hZ.indicator hS).comp measurable_swap).aemeasurable,
    lintegral_lintegral_swap (f := fun ω u => (R.intervalSet Corr len i hi).indicator
      (fun p => ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i hi p.2), p.1, R.state i (R.pre i hi p.2)))
        (u, ω)) ((hK.indicator hS).comp measurable_swap).aemeasurable]
  refine lintegral_congr (fun u => ?_)
  have hB : MeasurableSet {y : Π j : Iic i, X j | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y} :=
    (hCorr i).inter (((measurableSet_lt (R.measurable_time i) measurable_const)).inter
      (measurableSet_le measurable_const ((R.measurable_time i).add (hlen i))))
  have hsl := R.intervalSet_slice Corr len i hi u
  have hBm : MeasurableSet (R.pre i hi ⁻¹'
      {y : Π j : Iic i, X j | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y}) :=
    R.measurable_pre i hi hB
  have slice : ∀ g : ℝ × Ω → ℝ≥0∞, ∫⁻ ω, (R.intervalSet Corr len i hi).indicator g (u, ω) ∂P =
      ∫⁻ ω in R.pre i hi ⁻¹'
        {y : Π j : Iic i, X j | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y},
          g (u, ω) ∂P := by
    intro g
    rw [← lintegral_indicator hBm]
    refine lintegral_congr (fun ω => ?_)
    have hm : (u, ω) ∈ R.intervalSet Corr len i hi ↔ ω ∈ R.pre i hi ⁻¹'
        {y : Π j : Iic i, X j | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y} :=
      Set.ext_iff.1 hsl ω
    by_cases h : (u, ω) ∈ R.intervalSet Corr len i hi
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hm.2 h'))]
  rw [slice, slice]
  rcases hcorr with h1 | hemp
  · exact K.markov i hi h1 u _ hB (fun y hy => hy.2.1.le) (φ u) (hφ.comp measurable_prodMk_left)
  · have h0 : {y : Π j : Iic i, X j | y ∈ Corr i ∧ R.time i y < u ∧ u ≤ R.time i y + len i y} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun y hy => hemp y hy.1)
    rw [h0]
    simp

/-- Chain of visited times, `time_k(ω)` for `k ≤ n` (and `0` beyond, never used). -/
def tAt (R : ComparisonRun P q uMin uMax μ η n) (ω : Ω) (k : ℕ) : ℝ :=
  if h : k ≤ n then R.time k (R.pre k h ω) else 0

theorem tAt_of_le (k : ℕ) (hk : k ≤ n) (ω : Ω) : R.tAt ω k = R.time k (R.pre k hk ω) := by
  simp [tAt, hk]

/-- The completed intervals of the corrector rounds are disjoint, lie in `(u_min, u_max]`, so that at most one
of them contains a given time. -/
theorem sum_indicator_le (Corr : (i : ℕ) → Set (Π j : Iic i, X j))
    (len : (i : ℕ) → (Π j : Iic i, X j) → ℝ) (φ : ℝ → E → ℝ≥0∞) (ω : Ω)
    (hC0 : ∀ y : Hist X 0, y ∉ Corr 0)
    (hmem : ∀ i (hi : i ≤ n), 1 ≤ i → R.time i (R.pre i hi ω) ∈ Set.Icc uMin uMax)
    (htime : ∀ i (hi : i + 1 ≤ n), 1 ≤ i →
      R.time i (R.pre i (Nat.le_of_succ_le hi) ω) ≤ R.time (i + 1) (R.pre (i + 1) hi ω))
    (hlen : ∀ i (hi : i + 1 ≤ n), 1 ≤ i → R.pre i (Nat.le_of_succ_le hi) ω ∈ Corr i →
      R.time i (R.pre i (Nat.le_of_succ_le hi) ω) + len i (R.pre i (Nat.le_of_succ_le hi) ω) ≤
        R.time (i + 1) (R.pre (i + 1) hi ω)) (u : ℝ) :
    ∑ i : Fin n, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p => φ p.1 (R.Z p.1 p.2)) (u, ω) ≤
      (Set.Ioc uMin uMax).indicator (fun u => φ u (R.Z u ω)) u := by
  have chain : ∀ i k, 1 ≤ i → i ≤ k → k ≤ n → R.tAt ω i ≤ R.tAt ω k := by
    intro i k h1 hik
    induction k, hik using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hik ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      rw [R.tAt_of_le k (Nat.le_of_succ_le hk), R.tAt_of_le (k + 1) hk]
      exact htime k hk (le_trans h1 hik)
  -- membership in the interval of round `i` implies the bounds
  have bounds : ∀ i : Fin n, (u, ω) ∈ R.intervalSet Corr len i (Nat.le_of_lt i.isLt) →
      R.tAt ω i < u ∧ u ≤ R.tAt ω (i + 1) ∧ u ∈ Set.Ioc uMin uMax := by
    intro i hu
    have hi1 : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    obtain ⟨hc, hlt, hle⟩ := hu
    have hpos : 1 ≤ (i : ℕ) := by
      have key : ∀ (k : ℕ) (hk : k = 0) (y : Hist X k), y ∉ Corr k := by
        intro k hk
        subst hk
        exact hC0
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · exact absurd hc (key _ h0 _)
      · exact h0
    have hle' := hlen i hi1 hpos hc
    rw [R.tAt_of_le i (Nat.le_of_lt i.isLt), R.tAt_of_le (i + 1) hi1]
    refine ⟨hlt, hle.trans hle', ?_⟩
    exact ⟨(hmem i (Nat.le_of_lt i.isLt) hpos).1.trans_lt hlt,
      (hle.trans hle').trans (hmem (i + 1) hi1 (by omega)).2⟩
  by_cases hex : ∃ i : Fin n, (u, ω) ∈ R.intervalSet Corr len i (Nat.le_of_lt i.isLt)
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsingle : ∀ j : Fin n, j ≠ i₀ →
        (R.intervalSet Corr len j (Nat.le_of_lt j.isLt)).indicator
          (fun p => φ p.1 (R.Z p.1 p.2)) (u, ω) = 0 := by
      intro j hj
      apply Set.indicator_of_notMem
      intro hjmem
      have b0 := bounds i₀ hi₀
      have bj := bounds j hjmem
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · -- j < i₀ : u ≤ time_{j+1} ≤ time_{i₀} < u
        have := chain ((j : ℕ) + 1) i₀ (by omega) (by omega) (Nat.le_of_lt i₀.isLt)
        linarith [bj.2.1, b0.1]
      · have := chain ((i₀ : ℕ) + 1) j (by omega) (by omega) (Nat.le_of_lt j.isLt)
        linarith [b0.2.1, bj.1]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => hsingle j hj) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Set.indicator_of_mem hi₀, Set.indicator_of_mem (bounds i₀ hi₀).2.2]
  · push Not at hex
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
          (fun p => φ p.1 (R.Z p.1 p.2)) (u, ω) = 0 :=
      fun i _ => Set.indicator_of_notMem (hex i) _
    rw [Finset.sum_eq_zero h0]
    exact bot_le

include hCorr hlen hφ in
theorem measurable_F1 (i : ℕ) (hi : i ≤ n) :
    Measurable ((R.intervalSet Corr len i hi).indicator (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2))) :=
  (hφ.comp (measurable_fst.prodMk R.measurable_Z)).indicator
    (R.measurableSet_intervalSet Corr hCorr len hlen i hi)

include hCorr hlen hφ in
theorem measurable_F2 (i : ℕ) (hi : i ≤ n) :
    Measurable ((R.intervalSet Corr len i hi).indicator
      (fun p : ℝ × Ω => ∫⁻ z, φ p.1 z ∂K.Ktrans
        (R.time i (R.pre i hi p.2), p.1, R.state i (R.pre i hi p.2)))) := by
  have := K.isMarkov
  have hk : Measurable (fun a : ℝ × ℝ × E => ∫⁻ z, φ a.2.1 z ∂K.Ktrans a) :=
    Measurable.lintegral_kernel_prod_right' (κ := K.Ktrans)
      (f := fun p : (ℝ × ℝ × E) × E => φ p.1.2.1 p.2)
      (hφ.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  exact (hk.comp (((((R.measurable_time i).comp (R.measurable_pre i hi)).comp measurable_snd).prodMk
      (measurable_fst.prodMk
        (((R.measurable_state i).comp (R.measurable_pre i hi)).comp measurable_snd))))).indicator
    (R.measurableSet_intervalSet Corr hCorr len hlen i hi)

omit hφ in
theorem roundCost_eq (i : ℕ) (hi : i ≤ n) (φ : ℝ → E → ℝ≥0∞) (ω : Ω) :
    (Corr i).indicator (R.roundCost K len φ i) (R.pre i hi ω) =
      ∫⁻ u, (R.intervalSet Corr len i hi).indicator
        (fun p : ℝ × Ω => ∫⁻ z, φ p.1 z ∂K.Ktrans
          (R.time i (R.pre i hi p.2), p.1, R.state i (R.pre i hi p.2))) (u, ω) := by
  by_cases hc : R.pre i hi ω ∈ Corr i
  · rw [Set.indicator_of_mem hc, roundCost, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr (fun u => ?_)
    by_cases hu : u ∈ Set.Ioc (R.time i (R.pre i hi ω)) (R.time i (R.pre i hi ω) + len i (R.pre i hi ω))
    · have hS : (u, ω) ∈ R.intervalSet Corr len i hi := ⟨hc, hu.1, hu.2⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hS]
    · have hS : (u, ω) ∉ R.intervalSet Corr len i hi := fun h => hu ⟨h.2.1, h.2.2⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hS]
  · rw [Set.indicator_of_notMem hc]
    have h0 : ∀ u, (u, ω) ∉ R.intervalSet Corr len i hi := fun u h => hc h.1
    simp [Set.indicator_of_notMem (h0 _)]

include hCorr hlen hφ in
/-- **The score error along the exact diffusion** (proof of `thm:main`): the expected sum, over the corrector
rounds, of the conditional expected cost along the exact transition from the starting state, is at most the
integral of `𝔼_{q_u} φ_u` over `(u_min, u_max]`. -/
theorem score_accounting
    (hC0 : ∀ y : Hist X 0, y ∉ Corr 0)
    (htime : ∀ᵐ ω ∂P, ∀ i (hi : i + 1 ≤ n), 1 ≤ i →
      R.time i (R.pre i (Nat.le_of_succ_le hi) ω) ≤ R.time (i + 1) (R.pre (i + 1) hi ω))
    (hlen_le : ∀ᵐ ω ∂P, ∀ i (hi : i + 1 ≤ n), 1 ≤ i → R.pre i (Nat.le_of_succ_le hi) ω ∈ Corr i →
      R.time i (R.pre i (Nat.le_of_succ_le hi) ω) + len i (R.pre i (Nat.le_of_succ_le hi) ω) ≤
        R.time (i + 1) (R.pre (i + 1) hi ω)) :
    ∫⁻ x, ∑ i : Fin n, (Corr i).indicator (R.roundCost K len φ i)
        (frestrictLe₂ (Nat.le_of_lt i.isLt) x) ∂(finiteHistoryLaw μ η n) ≤
      ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u := by
  have := K.isMarkov
  rw [← R.law_H]
  refine (lintegral_map_le _ R.measurable_H.aemeasurable).trans ?_
  -- the integrand along the realization, as an integral over time
  have e1 : ∀ ω, ∑ i : Fin n, (Corr i).indicator (R.roundCost K len φ i)
        (frestrictLe₂ (Nat.le_of_lt i.isLt) (R.H ω)) =
      ∑ i : Fin n, ∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i (Nat.le_of_lt i.isLt) p.2), p.1,
          R.state i (R.pre i (Nat.le_of_lt i.isLt) p.2))) (u, ω) :=
    fun ω => Finset.sum_congr rfl (fun i _ => R.roundCost_eq K Corr len i (Nat.le_of_lt i.isLt) φ ω)
  simp only [e1]
  have m2 : ∀ i : Fin n, Measurable (fun ω => ∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i (Nat.le_of_lt i.isLt) p.2), p.1,
          R.state i (R.pre i (Nat.le_of_lt i.isLt) p.2))) (u, ω)) := fun i =>
    ((R.measurable_F2 K Corr hCorr len hlen φ hφ i (Nat.le_of_lt i.isLt)).comp
      measurable_swap).lintegral_prod_right'
  have m1 : ∀ i : Fin n, Measurable (fun ω => ∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) (u, ω)) := fun i =>
    ((R.measurable_F1 Corr hCorr len hlen φ hφ i (Nat.le_of_lt i.isLt)).comp
      measurable_swap).lintegral_prod_right'
  rw [lintegral_finsetSum _ (fun i _ => m2 i)]
  have hcorr : ∀ i : Fin n, 1 ≤ (i : ℕ) ∨ ∀ y : Hist X i, y ∉ Corr i := by
    intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · right
      have key : ∀ (k : ℕ) (hk : k = 0) (y : Hist X k), y ∉ Corr k := by
        intro k hk
        subst hk
        exact hC0
      exact key _ h0
    · left
      exact h0
  have e2 : ∀ i : Fin n, ∫⁻ ω, (∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => ∫⁻ z, φ p.1 z ∂K.Ktrans (R.time i (R.pre i (Nat.le_of_lt i.isLt) p.2), p.1,
          R.state i (R.pre i (Nat.le_of_lt i.isLt) p.2))) (u, ω)) ∂P =
      ∫⁻ ω, (∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) (u, ω)) ∂P := fun i =>
    (R.lintegral_intervalSet_markov K Corr hCorr len hlen φ hφ i (Nat.le_of_lt i.isLt) (hcorr i)).symm
  simp only [e2]
  rw [← lintegral_finsetSum _ (fun i _ => m1 i)]
  have e3 : ∀ ω, ∑ i : Fin n, ∫⁻ u, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) (u, ω) =
      ∫⁻ u, ∑ i : Fin n, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
        (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) (u, ω) := fun ω =>
    (lintegral_finsetSum (Finset.univ : Finset (Fin n)) (fun (i : Fin n) _ =>
      (R.measurable_F1 Corr hCorr len hlen φ hφ i (Nat.le_of_lt i.isLt)).comp
        (measurable_id.prodMk measurable_const))).symm
  simp only [e3]
  have hZ : Measurable (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) :=
    hφ.comp (measurable_fst.prodMk R.measurable_Z)
  calc ∫⁻ ω, (∫⁻ u, ∑ i : Fin n, (R.intervalSet Corr len i (Nat.le_of_lt i.isLt)).indicator
          (fun p : ℝ × Ω => φ p.1 (R.Z p.1 p.2)) (u, ω)) ∂P
      ≤ ∫⁻ ω, (∫⁻ u in Set.Ioc uMin uMax, φ u (R.Z u ω)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [R.time_mem, htime, hlen_le] with ω h1 h2 h3
        rw [← lintegral_indicator measurableSet_Ioc]
        exact lintegral_mono (fun u => R.sum_indicator_le Corr len φ ω hC0 h1 h2 h3 u)
    _ = ∫⁻ u in Set.Ioc uMin uMax, (∫⁻ ω, φ u (R.Z u ω) ∂P) := by
        refine lintegral_lintegral_swap (f := fun ω u => φ u (R.Z u ω)) ?_
        exact (hZ.comp measurable_swap).aemeasurable
    _ = ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u := by
        refine setLIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
        have hu' : u ∈ Set.Icc uMin uMax := ⟨hu.1.le, hu.2⟩
        have hfu : Measurable (φ u) := hφ.comp measurable_prodMk_left
        rw [← R.Z_law u hu', lintegral_map hfu (R.measurable_Z_at u)]

end Accounting

end ComparisonRun

end SqrtDiffusion.Algorithm.V3Comparison
