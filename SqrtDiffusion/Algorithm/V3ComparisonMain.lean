import SqrtDiffusion.Algorithm.V3ComparisonHybrid
import SqrtDiffusion.Algorithm.V3ComparisonAccounting

/-! # `thm:main` from the four claims

`top_down_proof.tex`, Section 4.3 (*Four claims*) and 4.4 (*Proof of `thm:main`*);
`docs/implementation/V3-comparison.md`.

The four claims are hypotheses, packaged in `MainClaims`, in the abstract run model of `V3ComparisonRun`:

* the comparison process is `finiteHistoryLaw μ κc n` (kernels `κc`), realized from one exact diffusion
  (`R : ComparisonRun`, `K : R.Markov`); the implementation is `finiteHistoryLaw μ κi n` (kernels `κi`);
  round `0` is the initialization (`init`: `𝖧²(q_{u_min}, 𝒩(0, I)) ≤ ξ²/(2 C_T W)`);
  every round `i ≥ 1` outside `Corr i` is a predictor/test round with `κc i = κi i` (`same_kernels`: *at a common
  history, the two processes run the same predictor and tests with the same score oracle*);
  `Corr i` are the corrector rounds, whose completed interval is `(time_i, time_i + len_i]`;
* round `0` has no time/state readout and is not a corrector round (`Corr_zero`); `time_mono`, `len_le` are required for `i ≥ 1`;
* **Claim A** (`claimA`): a certified corrector round has conditional squared Hellinger distance at most
  `a_loc + (C_A/η) · 𝔼_exact ∫_I φ_u(Z_u) du` (the cost along the exact transition, `ComparisonRun.roundCost`), with
  `φ_u = ‖m̂_u - m_u‖²` (the document has `min{·, R_h²}`, which is smaller, and the strength `η_I ≥ η` of the
  interval, so `C/η_I ≤ C/η`);
* **Claim B** (`claimB`): before the flag, every corrector round is certified (its starting point and candidate satisfy
  the hypotheses of Claim A);
* **Claim C** (`claimC`): `𝖯_comp(first exception) ≤ 𝔏₂^C ε_sc²/η + ξ²/(C W)`
  (`V3Comparison.firstException_prob_le'` for the potential intervals of the grid);
* **Claim D** (`claimD`): before the first exception the run stays within the budget `Q_good` and no coarse step of
  length at most `2 h_f` is rejected: `Rej ⊆ Exc` and `{budget exhausted} ∖ Exc ⊆ {Q_good > N}`, with
  `W_0 ≤ n_0 L_c` and `𝔼(Q_good - W_0)² ≤ V_0 ≤ (n_0 L_c)²`;
* the flag is raised only at the first exception, at the exhaustion of the budget, or at a rejection of a coarse
  step of length at most `2 h_f` (`flag_sub`).

`main_tv_le`: `TV(𝖯_comp ∘ out, 𝖯 ∘ out) ≤ ε₁ + √(7 ε₂)` with
`ε₁ = 𝔏₂^C ε_sc²/η + ξ²/(C W) + V₀/(N - W₀)²` (`N > W₀`) and
`ε₂ = ξ²/(2 C_T W) + W a_loc + C_A L_u ε_sc²/η`: this is `lem:hybrid-comparison` with the flag rare
(`eq:eps1`) and the local errors small (`eq:eps2`).  The final arithmetic (`B`, the cases of `N`) is in
`V3ComparisonFinal`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
open scoped Classical

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **The four claims** of `top_down_proof.tex`, Section 4.3, in the abstract run model (see the module header). -/
structure MainClaims
    {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
    {κc : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
    [∀ i, IsMarkovKernel (κc i)] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ → Measure E} {uMin uMax : ℝ}
    (R : ComparisonRun P q uMin uMax μ κc n) (K : R.Markov)
    (κi : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))) [∀ i, IsMarkovKernel (κi i)]
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (φ : ℝ → E → ℝ≥0∞)
    (η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ) where
  -- the corrector rounds
  Corr : (i : ℕ) → Set (Hist X i)
  len : (i : ℕ) → Hist X i → ℝ
  Cert : (i : ℕ) → Set (Hist X i)
  measurable_Corr : ∀ i, MeasurableSet (Corr i)
  measurable_len : ∀ i, Measurable (len i)
  measurable_φ : Measurable (Function.uncurry φ)
  /-- round `0` is the initialization: it is not a corrector round (and carries no time readout) -/
  Corr_zero : ∀ y : Hist X 0, y ∉ Corr 0
  /-- visited times are non-decreasing and the completed interval of a corrector round ends before the next visited time -/
  time_mono : ∀ᵐ ω ∂P, ∀ i (hi : i + 1 ≤ n), 1 ≤ i →
    R.time i (R.pre i (Nat.le_of_succ_le hi) ω) ≤ R.time (i + 1) (R.pre (i + 1) hi ω)
  len_le : ∀ᵐ ω ∂P, ∀ i (hi : i + 1 ≤ n), 1 ≤ i → R.pre i (Nat.le_of_succ_le hi) ω ∈ Corr i →
    R.time i (R.pre i (Nat.le_of_succ_le hi) ω) + len i (R.pre i (Nat.le_of_succ_le hi) ω) ≤
      R.time (i + 1) (R.pre (i + 1) hi ω)
  /-- the score error assumption `eq:score-assumption-normalized` for the cost `φ` -/
  score_error : ∀ u ∈ Set.Icc uMin uMax, ∫⁻ z, φ u z ∂q u ≤ ENNReal.ofReal (εsc ^ 2)
  -- initialization, predictor and tests, corrector
  init : ∀ y : Hist X 0, squaredHellinger (κc 0 y) (κi 0 y) ≤ εinit
  same_kernels : ∀ i, 1 ≤ i → ∀ y : Hist X i, y ∉ Corr i → κc i y = κi i y
  /-- Claim B -/
  claimB : ∀ i (y : Hist X i), y ∈ Corr i → y ∉ flagSet σ i → y ∈ Cert i
  /-- Claim A -/
  claimA : ∀ i (y : Hist X i), y ∈ Corr i → y ∈ Cert i →
    ENNReal.ofReal (squaredHellinger (κc i y) (κi i y)) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * R.roundCost K len φ i y
  /-- each potential interval is completed at most once: at most `W` corrector rounds before the flag -/
  corr_count : ∀ x : Hist X n,
    ((Finset.univ.filter (fun i : Fin n =>
      frestrictLe₂ (Nat.le_of_lt i.isLt) x ∈ Corr i ∧
        frestrictLe₂ (Nat.le_of_lt i.isLt) x ∉ flagSet σ i)).card : ℝ) ≤ W
  -- Claims C, D and the flag
  Exc : Set (Hist X n)
  Rej : Set (Hist X n)
  Exh : Set (Hist X n)
  Qgood : Hist X n → ℝ
  measurable_Qgood : Measurable Qgood
  flag_sub : flagSet σ n ⊆ Exc ∪ Rej ∪ Exh
  /-- Claim C -/
  claimC : (finiteHistoryLaw μ κc n).real Exc ≤ LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W)
  /-- Claim D -/
  rej_sub : Rej ⊆ Exc
  exh_sub : Exh ∩ Excᶜ ⊆ {x | N < Qgood x}
  W0_le : W0 ≤ n0 * Lc
  V0_moment : ∫⁻ x, ENNReal.ofReal ((Qgood x - W0) ^ 2) ∂(finiteHistoryLaw μ κc n) ≤ ENNReal.ofReal V0
  V0_nonneg : 0 ≤ V0
  V0_le : V0 ≤ (n0 * Lc) ^ 2

section Proof

variable [∀ i, MeasurableSpace.CountablyGenerated (X i)]
variable {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
  {κc : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
  [∀ i, IsMarkovKernel (κc i)] {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ → Measure E} {uMin uMax : ℝ}
  {R : ComparisonRun P q uMin uMax μ κc n} {K : R.Markov}
  {κi : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))} [∀ i, IsMarkovKernel (κi i)]
  {σ : (i : ℕ) → (Π j : Iic i, X j) → Bool} {φ : ℝ → E → ℝ≥0∞}
  {η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ}

/-- One round: the contribution before the flag is the initialization (round `0`) or, on a corrector round before the
flag, `a_loc + (C_A/η)` times the conditional cost along the exact transition (Claims A and B). -/
theorem MainClaims.roundTerm_le
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (i : ℕ) (y : Hist X i) :
    ENNReal.ofReal (roundTerm σ κc κi i y) ≤
      (if i = 0 then ENNReal.ofReal εinit else 0) +
        (if y ∈ C.Corr i ∧ y ∉ flagSet σ i then
          ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * ComparisonRun.roundCost R K C.len φ i y else 0) := by
  unfold roundTerm
  by_cases hf : firstStopFlag (prefixDecisions σ i) y = true
  · simp [hf]
  · have hnf : y ∉ flagSet σ i := hf
    simp only [hf]
    by_cases hc : y ∈ C.Corr i
    · have hcond : y ∈ C.Corr i ∧ y ∉ flagSet σ i := ⟨hc, hnf⟩
      simp only [hcond]
      refine (C.claimA i y hc (C.claimB i y hc hnf)).trans ?_
      exact le_add_of_nonneg_left bot_le
    · by_cases hi : i = 0
      · subst hi
        simp only [ite_true]
        exact (ENNReal.ofReal_le_ofReal (C.init y)).trans le_self_add
      · have hk := C.same_kernels i (Nat.one_le_iff_ne_zero.2 hi) y hc
        have h0 : squaredHellinger (κc i y) (κi i y) = 0 := by simp [hk]
        simp [h0]

/-- The pointwise bound of the sum before the flag: the initialization, `W` corrector rounds at `a_loc`, and
`(C_A/η)` times the conditional costs of the corrector rounds. -/
theorem MainClaims.roundsBeforeFlag_le
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (haLoc : 0 ≤ aLoc)
    (x : Hist X n) :
    ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ≤
      ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc) + ENNReal.ofReal (CA / η) *
        ∑ i : Fin n, (C.Corr i).indicator (ComparisonRun.roundCost R K C.len φ i)
          (frestrictLe₂ (Nat.le_of_lt i.isLt) x) := by
  unfold roundsBeforeFlag
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => roundTerm_nonneg σ κc κi _ _)]
  set c1 : ℝ≥0∞ := ENNReal.ofReal (CA / η) with hc1
  let pre : (i : Fin n) → Hist X n → Hist X i := fun i x => frestrictLe₂ (Nat.le_of_lt i.isLt) x
  -- the two kinds of rounds
  have hA : ∑ i : Fin n, (if (i : ℕ) = 0 then ENNReal.ofReal εinit else 0) ≤ ENNReal.ofReal εinit := by
    by_cases hn : 0 < n
    · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have : n = 0 := by omega
      subst this
      simp
  have hB : ∑ i : Fin n, (if pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i then
        ENNReal.ofReal aLoc + c1 * ComparisonRun.roundCost R K C.len φ i (pre i x) else 0) ≤
      ENNReal.ofReal (W * aLoc) + c1 * ∑ i : Fin n, (C.Corr i).indicator
        (ComparisonRun.roundCost R K C.len φ i) (pre i x) := by
    have h1 : ∀ i : Fin n, (if pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i then
        ENNReal.ofReal aLoc + c1 * ComparisonRun.roundCost R K C.len φ i (pre i x) else 0) ≤
        (if pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i then ENNReal.ofReal aLoc else 0) +
          c1 * (C.Corr i).indicator (ComparisonRun.roundCost R K C.len φ i) (pre i x) := by
      intro i
      by_cases hc : pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i
      · simp only [hc, Set.indicator_of_mem hc.1]
        exact le_rfl
      · simp only [hc, ite_false]
        exact bot_le
    refine (Finset.sum_le_sum (fun i _ => h1 i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard := C.corr_count x
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ haLoc)
    exact hcard
  calc ∑ i : Fin n, ENNReal.ofReal (roundTerm σ κc κi i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
      ≤ ∑ i : Fin n, ((if (i : ℕ) = 0 then ENNReal.ofReal εinit else 0) +
          (if pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i then
            ENNReal.ofReal aLoc + c1 * ComparisonRun.roundCost R K C.len φ i (pre i x) else 0)) :=
        Finset.sum_le_sum (fun i _ => C.roundTerm_le i (pre i x))
    _ = ∑ i : Fin n, (if (i : ℕ) = 0 then ENNReal.ofReal εinit else 0) +
          ∑ i : Fin n, (if pre i x ∈ C.Corr i ∧ pre i x ∉ flagSet σ i then
            ENNReal.ofReal aLoc + c1 * ComparisonRun.roundCost R K C.len φ i (pre i x) else 0) :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add hA hB

/-- **`eq:eps2`**: the expected sum of the local squared Hellinger distances before the flag is at most
`ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u` (`L_u = u_max - u_min`): the initialization, the exponentially small
local terms of the at most `W` corrector rounds, and the score error accounted along the exact diffusion
(`ComparisonRun.score_accounting`). -/
theorem MainClaims.integral_roundsBeforeFlag_le
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx)
    (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hu : uMin ≤ uMax) :
    ∫ x, roundsBeforeFlag σ κc κi n x ∂(finiteHistoryLaw μ κc n) ≤
      εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin)) := by
  set Pc := finiteHistoryLaw μ κc n with hPc
  have hacc := R.score_accounting K C.Corr C.measurable_Corr C.len C.measurable_len φ C.measurable_φ
    C.Corr_zero C.time_mono C.len_le
  have hint : ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u ≤ ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) := by
    calc ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u
        ≤ ∫⁻ _u in Set.Ioc uMin uMax, ENNReal.ofReal (εsc ^ 2) :=
          setLIntegral_mono' measurableSet_Ioc (fun u hu' => C.score_error u ⟨hu'.1.le, hu'.2⟩)
      _ = ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (sq_nonneg εsc)]
  set G : Hist X n → ℝ≥0∞ := fun x => ∑ i : Fin n, (C.Corr i).indicator
    (ComparisonRun.roundCost R K C.len φ i) (frestrictLe₂ (Nat.le_of_lt i.isLt) x) with hG
  have hc1 : ENNReal.ofReal (CA / η) ≠ ∞ := ENNReal.ofReal_ne_top
  have hlint : ∫⁻ x, ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ∂Pc ≤
      ENNReal.ofReal (εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin))) := by
    calc ∫⁻ x, ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ∂Pc
        ≤ ∫⁻ x, ((ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * G x) ∂Pc :=
          lintegral_mono (fun x => C.roundsBeforeFlag_le haLoc x)
      _ = (ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * ∫⁻ x, G x ∂Pc := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hc1]
      _ ≤ (ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (hacc.trans hint))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hCA hη.le), ← ENNReal.ofReal_add hεinit
            (mul_nonneg hW haLoc), ← ENNReal.ofReal_add (add_nonneg hεinit (mul_nonneg hW haLoc))
            (mul_nonneg (div_nonneg hCA hη.le) (mul_nonneg (sq_nonneg εsc) (sub_nonneg.2 hu)))]
  have hnn : 0 ≤ εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin)) := by
    have := sub_nonneg.2 hu
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (fun x => roundsBeforeFlag_nonneg σ κc κi n x))
    (measurable_roundsBeforeFlag σ hσ κc κi n).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hnn hlint

/-- Chebyshev's inequality for `Q_good` (Claim D): `𝖯_comp(Q_good > N) ≤ V₀/(N - W₀)²` for `N > W₀`. -/
theorem MainClaims.chebyshev
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hNW : W0 < N) :
    (finiteHistoryLaw μ κc n).real {x | N < C.Qgood x} ≤ V0 / (N - W0) ^ 2 := by
  have h1 : 0 < N - W0 := sub_pos.2 hNW
  have hpos : 0 < (N - W0) ^ 2 := by positivity
  have hsub : {x | N < C.Qgood x} ⊆
      {x | ENNReal.ofReal ((N - W0) ^ 2) ≤ ENNReal.ofReal ((C.Qgood x - W0) ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    apply ENNReal.ofReal_le_ofReal
    have h2 : N - W0 < C.Qgood x - W0 := by linarith
    nlinarith
  have hfm : AEMeasurable (fun x => ENNReal.ofReal ((C.Qgood x - W0) ^ 2))
      (finiteHistoryLaw μ κc n) :=
    ((C.measurable_Qgood.sub_const W0).pow_const 2).ennreal_ofReal.aemeasurable
  have h := meas_ge_le_lintegral_div hfm (ε := ENNReal.ofReal ((N - W0) ^ 2))
    (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
  have h2 : (finiteHistoryLaw μ κc n) {x | N < C.Qgood x} ≤ ENNReal.ofReal (V0 / (N - W0) ^ 2) := by
    refine (measure_mono hsub).trans (h.trans ?_)
    rw [ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.div_le_div_right C.V0_moment _
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg C.V0_nonneg hpos.le) h2

/-- **`eq:eps1`**: the flag is rare. -/
theorem MainClaims.flag_prob_le
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hNW : W0 < N) :
    (finiteHistoryLaw μ κc n).real (flagSet σ n) ≤
      LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W) + V0 / (N - W0) ^ 2 := by
  have hsub : flagSet σ n ⊆ C.Exc ∪ {x | N < C.Qgood x} := by
    intro x hx
    have hx' := C.flag_sub hx
    by_cases he : x ∈ C.Exc
    · exact Or.inl he
    · refine Or.inr (C.exh_sub ⟨?_, he⟩)
      rcases hx' with (h | h) | h
      · exact absurd h he
      · exact absurd (C.rej_sub h) he
      · exact h
  calc (finiteHistoryLaw μ κc n).real (flagSet σ n)
      ≤ (finiteHistoryLaw μ κc n).real (C.Exc ∪ {x | N < C.Qgood x}) :=
        measureReal_mono hsub
    _ ≤ (finiteHistoryLaw μ κc n).real C.Exc + (finiteHistoryLaw μ κc n).real {x | N < C.Qgood x} :=
        measureReal_union_le _ _
    _ ≤ _ := by
        have h1 := C.claimC
        have h2 := C.chebyshev hNW
        linarith

/-- **`thm:main` from the four claims, before the final arithmetic**: the total variation distance between the output
of the comparison process and the output of the implementation is at most `ε₁ + √(7 ε₂)`, with the flag probability
`ε₁ = LC ε_sc²/η + ξ²/(C W) + V₀/(N - W₀)²` (Claims C and D) and the local errors
`ε₂ = ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u` (Claims A and B). -/
theorem main_tv_le
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx)
    (a : ∀ i, X i) (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hu : uMin ≤ uMax) (hNW : W0 < N)
    {F : Type*} [MeasurableSpace F] (out : Hist X n → F) (hout : Measurable out) :
    totalVariationDistance ((finiteHistoryLaw μ κc n).map out) ((finiteHistoryLaw μ κi n).map out) ≤
      (LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W) + V0 / (N - W0) ^ 2) +
        Real.sqrt (7 * (εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin)))) :=
  hybrid_comparison_map μ a σ hσ κc κi n out hout _ _ (C.flag_prob_le hNW)
    (C.integral_roundsBeforeFlag_le hσ haLoc hW hεinit hη hCA hu)

end Proof

end SqrtDiffusion.Algorithm.V3Comparison
