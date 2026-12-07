import Mathlib.Data.Fin.Tuple.Sort
import SqrtDiffusion.Tests.CovarianceProbe

/-! # The forward KL statistic (main_upper_v3, `eq:kl-quadrature-nodes`, `eq:forward-kl-statistic`)

Definitions only (plus elementary properties); stem `approxKL`.

* `approxKLMedian`: lower middle order statistic of a `Fin n → ℝ` family, with the counting
  characterisation, monotonicity, 1-Lipschitz continuity in the sup norm and the
  "strictly more than half of the entries in `[lo, hi]` implies the median is in `[lo, hi]`" lemma.
* Quadrature: `θ_j = 1 - 2^{-j}` (`j ≤ J`), `θ_{J+1} = 1`; weights `w_j = 2^{-j}` (`1 ≤ j ≤ J`),
  `w_{J+1} = 2^{-J}`, `w_0 = 0` (so a sum over all `j : Fin (J+2)` is the sum over `1 ≤ j ≤ J+1`);
  scales `v_j = √(1 + θ_j (v₊² - 1))`, `v₀ = 1`.
* The replica statistic `Ŝ_{KL,i} = (v₊ - 1) (Σ_{j=1}^{J+1} w_j F̂_{j,i} - F̂_{0,i})` as a pure function
  of the stored posterior mean estimates `m̂^{est,±}_{j,i}` (arrays `mp, mm`), the Gaussian directions
  `G_{j,i}`, the cache and the starting point `z` (residual `r̂_s = z - cache`), with node precision
  `a_j = v_j² a_h`.
* `approxKLStatistic`: median over the replicas `i : Fin Jc`.
* Field level: the stored estimate is `covarianceProbeEstimate field (s + log v_j) a_h z_j (v_j • cache) (± G)`
  at the nominal Euler point `z_j = z + (v_j - 1) • cache`; `approxKLExactStatistic` is the exact-score
  counterpart (the same arrays with the exact posterior mean).
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

/-! ### Lower middle order statistic -/

section Median

/-- Number of entries at most `t`. -/
def approxKLCountLE {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => a i ≤ t).card

/-- Number of entries at least `t`. -/
def approxKLCountGE {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t ≤ a i).card

/-- The lower middle order statistic: the entry of rank `⌊(n-1)/2⌋` (from 0) in non-decreasing order;
the middle entry for odd `n` and the lower of the two middle entries for even `n`. It is `0` for the
(unused) empty family. -/
def approxKLMedian {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  if h : 0 < n then (a ∘ Tuple.sort a) ⟨(n - 1) / 2, by omega⟩ else 0

variable {n : ℕ}

private theorem approxKL_card_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
  have := Fin.card_filter_val_lt (n := n) (m := k)
  rw [this]
  exact min_eq_right hk

private theorem approxKLCountLE_sort (a : Fin n → ℝ) (t : ℝ) :
    approxKLCountLE a t = (Finset.univ.filter fun j => (a ∘ Tuple.sort a) j ≤ t).card := by
  unfold approxKLCountLE
  rw [Finset.card_filter, Finset.card_filter]
  exact (Equiv.sum_comp (Tuple.sort a) (fun i => if a i ≤ t then 1 else 0)).symm

private theorem approxKLCountGE_sort (a : Fin n → ℝ) (t : ℝ) :
    approxKLCountGE a t = (Finset.univ.filter fun j => t ≤ (a ∘ Tuple.sort a) j).card := by
  unfold approxKLCountGE
  rw [Finset.card_filter, Finset.card_filter]
  exact (Equiv.sum_comp (Tuple.sort a) (fun i => if t ≤ a i then 1 else 0)).symm

theorem approxKLMedian_eq (a : Fin n → ℝ) (hn : 0 < n) :
    approxKLMedian a = (a ∘ Tuple.sort a) ⟨(n - 1) / 2, by omega⟩ := by
  simp [approxKLMedian, hn]

/-- The median is one of the entries. -/
theorem approxKLMedian_mem (a : Fin n → ℝ) (hn : 0 < n) : ∃ i, approxKLMedian a = a i := by
  rw [approxKLMedian_eq a hn]
  exact ⟨_, rfl⟩

/-- If more than `⌊(n-1)/2⌋` entries are at most `t`, the median is at most `t`. -/
theorem approxKLMedian_le_of_count (a : Fin n → ℝ) (hn : 0 < n) (t : ℝ)
    (h : (n - 1) / 2 < approxKLCountLE a t) : approxKLMedian a ≤ t := by
  by_contra hlt
  push Not at hlt
  rw [approxKLMedian_eq a hn] at hlt
  rw [approxKLCountLE_sort] at h
  have hmono := Tuple.monotone_sort a
  have hsub : (Finset.univ.filter fun j => (a ∘ Tuple.sort a) j ≤ t) ⊆
      Finset.univ.filter fun j : Fin n => j.val < (n - 1) / 2 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hjk
    push Not at hjk
    have : (⟨(n - 1) / 2, by omega⟩ : Fin n) ≤ j := hjk
    have := hmono this
    linarith
  have hcard := approxKL_card_val_lt n ((n - 1) / 2) (by omega)
  have := Finset.card_le_card hsub
  omega

/-- If at least `n - ⌊(n-1)/2⌋` entries are at least `t`, the median is at least `t`. -/
theorem approxKLMedian_ge_of_count (a : Fin n → ℝ) (hn : 0 < n) (t : ℝ)
    (h : n - (n - 1) / 2 ≤ approxKLCountGE a t) : t ≤ approxKLMedian a := by
  by_contra hlt
  push Not at hlt
  rw [approxKLMedian_eq a hn] at hlt
  rw [approxKLCountGE_sort] at h
  have hmono := Tuple.monotone_sort a
  have hsub : (Finset.univ.filter fun j => t ≤ (a ∘ Tuple.sort a) j) ⊆
      Finset.univ.filter fun j : Fin n => (n - 1) / 2 < j.val := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hjk
    push Not at hjk
    have : j ≤ (⟨(n - 1) / 2, by omega⟩ : Fin n) := hjk
    have := hmono this
    linarith
  have hcard : (Finset.univ.filter fun j : Fin n => (n - 1) / 2 < j.val).card =
      n - ((n - 1) / 2 + 1) := by
    have h1 : (Finset.univ.filter fun j : Fin n => (n - 1) / 2 < j.val) =
        (Finset.univ.filter fun j : Fin n => j.val < (n - 1) / 2 + 1)ᶜ := by
      ext j; simp
    rw [h1, Finset.card_compl, Fintype.card_fin, approxKL_card_val_lt n _ (by omega)]
  have := Finset.card_le_card hsub
  omega

/-- At least `⌊(n-1)/2⌋ + 1` entries are at most the median. -/
theorem approxKLCountLE_median (a : Fin n → ℝ) (hn : 0 < n) :
    (n - 1) / 2 < approxKLCountLE a (approxKLMedian a) := by
  rw [approxKLCountLE_sort, approxKLMedian_eq a hn]
  have hmono := Tuple.monotone_sort a
  have hsub : (Finset.univ.filter fun j : Fin n => j.val < (n - 1) / 2 + 1) ⊆
      Finset.univ.filter fun j => (a ∘ Tuple.sort a) j ≤ (a ∘ Tuple.sort a) ⟨(n - 1) / 2, by omega⟩ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hmono (show j ≤ (⟨(n - 1) / 2, by omega⟩ : Fin n) from Nat.lt_succ_iff.mp hj)
  have := Finset.card_le_card hsub
  rw [approxKL_card_val_lt n _ (by omega)] at this
  omega

/-- At least `n - ⌊(n-1)/2⌋` entries are at least the median. -/
theorem approxKLCountGE_median (a : Fin n → ℝ) (hn : 0 < n) :
    n - (n - 1) / 2 ≤ approxKLCountGE a (approxKLMedian a) := by
  rw [approxKLCountGE_sort, approxKLMedian_eq a hn]
  have hmono := Tuple.monotone_sort a
  have hsub : (Finset.univ.filter fun j : Fin n => ¬ j.val < (n - 1) / 2) ⊆
      Finset.univ.filter fun j => (a ∘ Tuple.sort a) ⟨(n - 1) / 2, by omega⟩ ≤ (a ∘ Tuple.sort a) j := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hmono (show (⟨(n - 1) / 2, by omega⟩ : Fin n) ≤ j from not_lt.mp hj)
  have := Finset.card_le_card hsub
  have h1 : (Finset.univ.filter fun j : Fin n => ¬ j.val < (n - 1) / 2) =
      (Finset.univ.filter fun j : Fin n => j.val < (n - 1) / 2)ᶜ := by
    ext j; simp
  rw [h1, Finset.card_compl, Fintype.card_fin, approxKL_card_val_lt n _ (by omega)] at this
  omega

/-- The median lies below any common upper bound of the entries. -/
theorem approxKLMedian_le (a : Fin n → ℝ) (hn : 0 < n) {t : ℝ} (h : ∀ i, a i ≤ t) :
    approxKLMedian a ≤ t := by
  obtain ⟨i, hi⟩ := approxKLMedian_mem a hn
  rw [hi]; exact h i

/-- The median lies above any common lower bound of the entries. -/
theorem le_approxKLMedian (a : Fin n → ℝ) (hn : 0 < n) {t : ℝ} (h : ∀ i, t ≤ a i) :
    t ≤ approxKLMedian a := by
  obtain ⟨i, hi⟩ := approxKLMedian_mem a hn
  rw [hi]; exact h i

/-- Monotonicity in the entries. -/
theorem approxKLMedian_mono (a b : Fin n → ℝ) (hn : 0 < n) (h : ∀ i, a i ≤ b i) :
    approxKLMedian a ≤ approxKLMedian b := by
  apply approxKLMedian_le_of_count a hn
  refine lt_of_lt_of_le (approxKLCountLE_median b hn) ?_
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (h i).trans hi

/-- The median is 1-Lipschitz in the sup norm: `|med a - med b| ≤ max_i |a_i - b_i|`
(here with an arbitrary common bound `ε` on `|a_i - b_i|`). -/
theorem approxKLMedian_sub_le (a b : Fin n → ℝ) (hn : 0 < n) {ε : ℝ}
    (h : ∀ i, |a i - b i| ≤ ε) : |approxKLMedian a - approxKLMedian b| ≤ ε := by
  have key : ∀ a b : Fin n → ℝ, (∀ i, |a i - b i| ≤ ε) →
      approxKLMedian a ≤ approxKLMedian b + ε := by
    intro a b h
    apply approxKLMedian_le_of_count a hn
    refine lt_of_lt_of_le (approxKLCountLE_median b hn) ?_
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := (abs_le.mp (h i)).2
    linarith
  have h1 := key a b h
  have h2 := key b a (fun i => by rw [abs_sub_comm]; exact h i)
  rw [abs_le]
  constructor <;> linarith

/-- Strictly more than half of the entries in `[lo, hi]` forces the median into `[lo, hi]`. -/
theorem approxKLMedian_mem_Icc_of_majority (a : Fin n → ℝ) {lo hi : ℝ}
    (h : n < 2 * (Finset.univ.filter fun i => a i ∈ Set.Icc lo hi).card) :
    lo ≤ approxKLMedian a ∧ approxKLMedian a ≤ hi := by
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at h
  constructor
  · apply approxKLMedian_ge_of_count a hn
    refine le_trans ?_ (Finset.card_le_card (s := Finset.univ.filter fun i => a i ∈ Set.Icc lo hi) ?_)
    · omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi ⊢
      exact hi.1
  · apply approxKLMedian_le_of_count a hn
    refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.univ.filter fun i => a i ∈ Set.Icc lo hi) ?_)
    · omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc] at hi ⊢
      exact hi.2

/-- Contrapositive form: if the median leaves `[lo, hi]`, at least half of the entries do. -/
theorem approxKLMedian_bad_card (a : Fin n → ℝ) {lo hi : ℝ}
    (h : ¬ (lo ≤ approxKLMedian a ∧ approxKLMedian a ≤ hi)) :
    2 * (Finset.univ.filter fun i => a i ∉ Set.Icc lo hi).card ≥ n := by
  by_contra hlt
  push Not at hlt
  apply h
  apply approxKLMedian_mem_Icc_of_majority
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => a i ∈ Set.Icc lo hi)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

end Median

/-! ### Quadrature nodes, weights and scales -/

/-- `θ_0 = 0`, `θ_j = 1 - 2^{-j}` for `1 ≤ j ≤ J`, `θ_{J+1} = 1`. -/
def approxKLTheta (J j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ J then 1 - (1 / 2 : ℝ) ^ j else 1

/-- `w_0 = 0`, `w_j = 2^{-j}` for `1 ≤ j ≤ J`, `w_{J+1} = 2^{-J}`. -/
def approxKLWeight (J j : ℕ) : ℝ := if j = 0 then 0 else if j ≤ J then (1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ J

/-- `v_j = √(1 + θ_j (v₊² - 1))`, with `v₊ = e^{3h}`. -/
def approxKLScale (vp : ℝ) (J j : ℕ) : ℝ := Real.sqrt (1 + approxKLTheta J j * (vp ^ 2 - 1))

/-- The equivalent precision `a_j = v_j² a_h` for the common variable `Y = e^s X₀`. -/
def approxKLPrecision (vp ah : ℝ) (J j : ℕ) : ℝ := approxKLScale vp J j ^ 2 * ah

theorem approxKLTheta_zero (J : ℕ) : approxKLTheta J 0 = 0 := by simp [approxKLTheta]

theorem approxKLTheta_last (J : ℕ) : approxKLTheta J (J + 1) = 1 := by
  simp [approxKLTheta]

theorem approxKLTheta_mem (J j : ℕ) : 0 ≤ approxKLTheta J j ∧ approxKLTheta J j ≤ 1 := by
  unfold approxKLTheta
  split_ifs
  · norm_num
  · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith
  · norm_num

theorem approxKLWeight_nonneg (J j : ℕ) : 0 ≤ approxKLWeight J j := by
  unfold approxKLWeight
  split_ifs <;> positivity

theorem approxKLWeight_zero (J : ℕ) : approxKLWeight J 0 = 0 := by simp [approxKLWeight]

theorem approxKLWeight_le_one (J j : ℕ) : approxKLWeight J j ≤ 1 := by
  unfold approxKLWeight
  split_ifs
  · norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem approxKL_geom_sum (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (if j = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ite_false]
    ring

/-- `Σ_{j=1}^{J+1} w_j = 1`. -/
theorem approxKLWeight_sum (J : ℕ) : ∑ j ∈ Finset.range (J + 2), approxKLWeight J j = 1 := by
  rw [Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range (J + 1), approxKLWeight J j =
      ∑ j ∈ Finset.range (J + 1), (if j = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [approxKLWeight, hj', ite_true]
  rw [h1, approxKL_geom_sum]
  have : approxKLWeight J (J + 1) = (1 / 2 : ℝ) ^ J := by
    simp [approxKLWeight]
  rw [this]; ring

/-- Sum over `Fin (J+2)`. -/
theorem approxKLWeight_sum_fin (J : ℕ) : ∑ j : Fin (J + 2), approxKLWeight J j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => approxKLWeight J j) (J + 2)]
  exact approxKLWeight_sum J

theorem one_le_approxKLScale {vp : ℝ} (hvp : 1 ≤ vp) (J j : ℕ) : 1 ≤ approxKLScale vp J j := by
  unfold approxKLScale
  have h0 := (approxKLTheta_mem J j).1
  have h1 : 0 ≤ vp ^ 2 - 1 := by nlinarith
  exact Real.one_le_sqrt.mpr (by nlinarith)

theorem approxKLScale_le {vp : ℝ} (hvp : 1 ≤ vp) (J j : ℕ) : approxKLScale vp J j ≤ vp := by
  unfold approxKLScale
  have h0 := (approxKLTheta_mem J j).2
  have h1 : 0 ≤ vp ^ 2 - 1 := by nlinarith
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith

theorem approxKLScale_zero (vp : ℝ) (J : ℕ) : approxKLScale vp J 0 = 1 := by
  simp [approxKLScale, approxKLTheta_zero]

theorem approxKLScale_last {vp : ℝ} (hvp : 1 ≤ vp) (J : ℕ) : approxKLScale vp J (J + 1) = vp := by
  unfold approxKLScale
  rw [approxKLTheta_last, one_mul, add_sub_cancel, Real.sqrt_sq (by linarith)]

theorem approxKLPrecision_zero (vp ah : ℝ) (J : ℕ) : approxKLPrecision vp ah J 0 = ah := by
  simp [approxKLPrecision, approxKLScale_zero]

theorem approxKLPrecision_ge {vp ah : ℝ} (hvp : 1 ≤ vp) (hah : 0 ≤ ah) (J j : ℕ) :
    ah ≤ approxKLPrecision vp ah J j := by
  unfold approxKLPrecision
  have := one_le_approxKLScale hvp J j
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ approxKLScale vp J j ^ 2 by nlinarith) hah]

theorem approxKLPrecision_le {vp ah : ℝ} (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hah : 0 ≤ ah) (J j : ℕ) :
    approxKLPrecision vp ah J j ≤ 4 * ah := by
  unfold approxKLPrecision
  have h1 := one_le_approxKLScale hvp J j
  have h2 := (approxKLScale_le hvp J j).trans hvp2
  nlinarith [mul_le_mul_of_nonneg_right (show approxKLScale vp J j ^ 2 ≤ 4 by nlinarith) hah]

/-! ### The replica statistic on stored estimate arrays -/

section Replica

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- `ζ̂ = v⁻¹ m̂^{est} - m̂^{cache}` (the offset of a stored posterior mean estimate). -/
def approxKLZeta (v : ℝ) (cache m : E) : E := v⁻¹ • m - cache

/-- `F̂ = r̂·(ζ̂⁺ + ζ̂⁻)/2 - v/(2√a) G·(ζ̂⁺ - ζ̂⁻)` with the node precision `a`. -/
def approxKLComponent (r G : E) (v a : ℝ) (ζp ζm : E) : ℝ :=
  ⟪r, (1 / 2 : ℝ) • (ζp + ζm)⟫ - v / (2 * Real.sqrt a) * ⟪G, ζp - ζm⟫

/-- `F̂_{j,i}` of node `j` from the stored estimates `mp j = m̂^{est,+}_{j,i}`, `mm j = m̂^{est,-}_{j,i}`
and the direction `G j = G_{j,i}`; precision `a_j = v_j² a_h`, residual `r̂_s = z - cache`. -/
def approxKLNodeComponent (vp ah : ℝ) (J : ℕ) (z cache : E) (G mp mm : Fin (J + 2) → E)
    (j : Fin (J + 2)) : ℝ :=
  approxKLComponent (z - cache) (G j) (approxKLScale vp J j) (approxKLPrecision vp ah J j)
    (approxKLZeta (approxKLScale vp J j) cache (mp j)) (approxKLZeta (approxKLScale vp J j) cache (mm j))

/-- The replica `Ŝ_{KL,i} = (v₊ - 1) (Σ_{j=1}^{J+1} w_j F̂_{j,i} - F̂_{0,i})`
(`approxKLWeight J 0 = 0`, so the sum runs over all `j : Fin (J+2)`). -/
def approxKLReplica (vp ah : ℝ) (J : ℕ) (z cache : E) (G mp mm : Fin (J + 2) → E) : ℝ :=
  (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j * approxKLNodeComponent vp ah J z cache G mp mm j -
    approxKLNodeComponent vp ah J z cache G mp mm 0)

/-- `Ŝ_KL`: the median of the `Jc` replicas (lower middle order statistic). -/
def approxKLStatistic (vp ah : ℝ) (J Jc : ℕ) (z cache : E) (G mp mm : Fin Jc → Fin (J + 2) → E) : ℝ :=
  approxKLMedian (fun i => approxKLReplica vp ah J z cache (G i) (mp i) (mm i))

/-- The test accepts iff `Ŝ_KL ≤ κ ℓ` (critical value `κ ℓ`, `ℓ = 𝔏₂⁻¹`). -/
def approxKLAccepts (vp ah : ℝ) (J Jc : ℕ) (z cache : E) (G mp mm : Fin Jc → Fin (J + 2) → E)
    (critical : ℝ) : Prop :=
  approxKLStatistic vp ah J Jc z cache G mp mm ≤ critical

/-- `v_j/(2√a_j) = 1/(2√a_h)` for the node precision `a_j = v_j² a_h`. -/
theorem approxKLComponent_node_coeff {vp ah : ℝ} (hvp : 1 ≤ vp) (hah : 0 < ah) (J j : ℕ) :
    approxKLScale vp J j / (2 * Real.sqrt (approxKLPrecision vp ah J j)) =
      1 / (2 * Real.sqrt ah) := by
  have hv : 1 ≤ approxKLScale vp J j := one_le_approxKLScale hvp J j
  have hpos : 0 < approxKLScale vp J j := by linarith
  have hs : Real.sqrt (approxKLPrecision vp ah J j) = approxKLScale vp J j * Real.sqrt ah := by
    unfold approxKLPrecision
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  rw [hs]
  have : 0 < Real.sqrt ah := Real.sqrt_pos.mpr hah
  field_simp

/-! ### Field level: the stored estimates at the nominal Euler points -/

/-- The nominal Euler point `z_j = z + (v_j - 1) m̂^{cache}`. -/
def approxKLPoint (vp : ℝ) (J : ℕ) (z cache : E) (j : Fin (J + 2)) : E :=
  z + (approxKLScale vp J j - 1) • cache

/-- The stored posterior mean estimate `m̂^{est,±}_{j,i}` at node `j` and direction `g`
(`g = ±G_{j,i}`): the returned estimate of the covariance probe at `(s + log v_j, z_j)` with
precision `a_h` and anchor `m̂_{u_j}^{cache} = v_j m̂_s^{cache}`. -/
def approxKLProbe (field : ℝ → E → E) (s vp ah : ℝ) (J : ℕ) (z cache : E) (j : Fin (J + 2))
    (g : E) : E :=
  covarianceProbeEstimate field (s + Real.log (approxKLScale vp J j)) ah
    (approxKLPoint vp J z cache j) (approxKLScale vp J j • cache) g

/-- The replica of the field `field` computed from the antithetic arrays `±G`. -/
def approxKLFieldReplica (field : ℝ → E → E) (s vp ah : ℝ) (J : ℕ) (z cache : E)
    (G : Fin (J + 2) → E) : ℝ :=
  approxKLReplica vp ah J z cache G (fun j => approxKLProbe field s vp ah J z cache j (G j))
    (fun j => approxKLProbe field s vp ah J z cache j (-G j))

/-- `Ŝ_KL` for the approximate field: the median of the field replicas. -/
def approxKLFieldStatistic (field : ℝ → E → E) (s vp ah : ℝ) (J Jc : ℕ) (z cache : E)
    (G : Fin Jc → Fin (J + 2) → E) : ℝ :=
  approxKLMedian (fun i => approxKLFieldReplica field s vp ah J z cache (G i))

/-- Exact-score replica `S_{KL,i}` at the same query points and cache. -/
def approxKLExactReplica (prior : Measure E) [IsProbabilityMeasure prior] (s vp ah : ℝ) (J : ℕ)
    (z cache : E) (G : Fin (J + 2) → E) : ℝ :=
  approxKLFieldReplica (Channel.posteriorMean prior) s vp ah J z cache G

/-- Exact-score median statistic `S_KL` (median of the exact replicas). -/
def approxKLExactStatistic (prior : Measure E) [IsProbabilityMeasure prior] (s vp ah : ℝ)
    (J Jc : ℕ) (z cache : E) (G : Fin Jc → Fin (J + 2) → E) : ℝ :=
  approxKLFieldStatistic (Channel.posteriorMean prior) s vp ah J Jc z cache G

end Replica

end SqrtDiffusion.Tests
