import SqrtDiffusion.Algorithm.V3SamplerChain
import SqrtDiffusion.Algorithm.V3ComparisonFinal

/-! # `thm:main` from the four claims, for an adaptive exact-transition chain

`docs/implementation/V3-sampler.md`.  The proof of `V3Comparison.main_final` with the abstract `ComparisonRun` replaced by
an `AdaptiveChain` (kernel-level Markov structure, `V3SamplerChain`): the score accounting is
`AdaptiveChain.score_accounting`, the first-stop flag and the sequential Hellinger comparison are those of
`V3ComparisonHybrid`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
open scoped Classical

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm.V3Comparison

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
variable {E : Type*} [MeasurableSpace E]

/-- **The four claims** of `top_down_proof.tex`, Section 4.3, for the chain `AC` (corrector rounds `AC.Corr`, step sizes
`AC.len`, cost `φ`); the comparison kernels are `κc`, the implementation kernels `κi`. -/
structure V3Claims
    {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
    {κc : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
    [∀ i, IsMarkovKernel (κc i)] {n : ℕ} {q : ℝ → Measure E} {uMin uMax : ℝ}
    (AC : AdaptiveChain q uMin uMax n μ κc)
    (κi : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))) [∀ i, IsMarkovKernel (κi i)]
    (σ : (i : ℕ) → (Π j : Iic i, X j) → Bool) (φ : ℝ → E → ℝ≥0∞)
    (η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ) where
  Cert : (i : ℕ) → Set (Hist X i)
  measurable_φ : Measurable (Function.uncurry φ)
  /-- the score error assumption `eq:score-assumption-normalized` for the cost `φ` -/
  score_error : ∀ u ∈ Set.Icc uMin uMax, ∫⁻ z, φ u z ∂q u ≤ ENNReal.ofReal (εsc ^ 2)
  init : ∀ y : Hist X 0, squaredHellinger (κc 0 y) (κi 0 y) ≤ εinit
  same_kernels : ∀ i, 1 ≤ i → ∀ y : Hist X i, y ∉ AC.Corr i → κc i y = κi i y
  /-- the recorded histories that follow the rules of the loop (almost sure) -/
  Good : Set (Hist X n)
  ae_good : ∀ᵐ x ∂(finiteHistoryLaw μ κc n), x ∈ Good
  /-- Claim B -/
  claimB : ∀ x ∈ Good, ∀ (i : ℕ) (hi : i < n), frestrictLe₂ hi.le x ∈ AC.Corr i →
    frestrictLe₂ hi.le x ∉ flagSet σ i → frestrictLe₂ hi.le x ∈ Cert i
  /-- Claim A -/
  claimA : ∀ i (y : Hist X i), y ∈ AC.Corr i → y ∈ Cert i →
    ENNReal.ofReal (squaredHellinger (κc i y) (κi i y)) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * AC.roundCost φ i y
  /-- each potential interval is completed at most once: at most `W` corrector rounds before the flag -/
  corr_count : ∀ x ∈ Good,
    ((Finset.univ.filter (fun i : Fin n =>
      frestrictLe₂ (Nat.le_of_lt i.isLt) x ∈ AC.Corr i ∧
        frestrictLe₂ (Nat.le_of_lt i.isLt) x ∉ flagSet σ i)).card : ℝ) ≤ W
  Exc : Set (Hist X n)
  Rej : Set (Hist X n)
  Exh : Set (Hist X n)
  Qgood : Hist X n → ℝ
  measurable_Qgood : Measurable Qgood
  flag_sub : ∀ x ∈ Good, x ∈ flagSet σ n → x ∈ Exc ∪ Rej ∪ Exh
  /-- Claim C -/
  claimC : (finiteHistoryLaw μ κc n).real Exc ≤ LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W)
  /-- Claim D -/
  rej_sub : ∀ x ∈ Good, x ∈ Rej → x ∈ Exc
  exh_sub : ∀ x ∈ Good, x ∈ Exh → x ∉ Exc → N < Qgood x
  W0_le : W0 ≤ n0 * Lc
  V0_moment : ∫⁻ x, ENNReal.ofReal ((Qgood x - W0) ^ 2) ∂(finiteHistoryLaw μ κc n) ≤ ENNReal.ofReal V0
  V0_nonneg : 0 ≤ V0
  V0_le : V0 ≤ (n0 * Lc) ^ 2

section Proof

variable [∀ i, MeasurableSpace.CountablyGenerated (X i)]
variable {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
  {κc : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))}
  [∀ i, IsMarkovKernel (κc i)] {n : ℕ} {q : ℝ → Measure E} {uMin uMax : ℝ}
  {AC : AdaptiveChain q uMin uMax n μ κc}
  {κi : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))} [∀ i, IsMarkovKernel (κi i)]
  {σ : (i : ℕ) → (Π j : Iic i, X j) → Bool} {φ : ℝ → E → ℝ≥0∞}
  {η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ}

/-- One round: the contribution before the flag is the initialization (round `0`) or, on a corrector round before the
flag, `a_loc + (C_A/η)` times the conditional cost along the exact transition (Claims A and B). -/
theorem V3Claims.roundTerm_le
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (i : ℕ) (y : Hist X i)
    (hB : y ∈ AC.Corr i → y ∉ flagSet σ i → y ∈ C.Cert i) :
    ENNReal.ofReal (roundTerm σ κc κi i y) ≤
      (if i = 0 then ENNReal.ofReal εinit else 0) +
        (if y ∈ AC.Corr i ∧ y ∉ flagSet σ i then
          ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * AC.roundCost φ i y else 0) := by
  unfold roundTerm
  by_cases hf : firstStopFlag (prefixDecisions σ i) y = true
  · simp [hf]
  · have hnf : y ∉ flagSet σ i := hf
    simp only [hf]
    by_cases hc : y ∈ AC.Corr i
    · have hcond : y ∈ AC.Corr i ∧ y ∉ flagSet σ i := ⟨hc, hnf⟩
      simp only [hcond]
      refine (C.claimA i y hc (hB hc hnf)).trans ?_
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
theorem V3Claims.roundsBeforeFlag_le
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (haLoc : 0 ≤ aLoc)
    (x : Hist X n) (hx : x ∈ C.Good) :
    ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ≤
      ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc) + ENNReal.ofReal (CA / η) *
        ∑ i : Fin n, (AC.Corr i).indicator (AC.roundCost φ i)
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
  have hB : ∑ i : Fin n, (if pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i then
        ENNReal.ofReal aLoc + c1 * AC.roundCost φ i (pre i x) else 0) ≤
      ENNReal.ofReal (W * aLoc) + c1 * ∑ i : Fin n, (AC.Corr i).indicator
        (AC.roundCost φ i) (pre i x) := by
    have h1 : ∀ i : Fin n, (if pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i then
        ENNReal.ofReal aLoc + c1 * AC.roundCost φ i (pre i x) else 0) ≤
        (if pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i then ENNReal.ofReal aLoc else 0) +
          c1 * (AC.Corr i).indicator (AC.roundCost φ i) (pre i x) := by
      intro i
      by_cases hc : pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i
      · simp only [hc, Set.indicator_of_mem hc.1]
        exact le_rfl
      · simp only [hc, ite_false]
        exact bot_le
    refine (Finset.sum_le_sum (fun i _ => h1 i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ le_rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard := C.corr_count x hx
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ haLoc)
    exact hcard
  calc ∑ i : Fin n, ENNReal.ofReal (roundTerm σ κc κi i (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
      ≤ ∑ i : Fin n, ((if (i : ℕ) = 0 then ENNReal.ofReal εinit else 0) +
          (if pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i then
            ENNReal.ofReal aLoc + c1 * AC.roundCost φ i (pre i x) else 0)) :=
        Finset.sum_le_sum (fun i _ => C.roundTerm_le i (pre i x) (fun hc hnf => C.claimB x hx i i.isLt hc hnf))
    _ = ∑ i : Fin n, (if (i : ℕ) = 0 then ENNReal.ofReal εinit else 0) +
          ∑ i : Fin n, (if pre i x ∈ AC.Corr i ∧ pre i x ∉ flagSet σ i then
            ENNReal.ofReal aLoc + c1 * AC.roundCost φ i (pre i x) else 0) :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add hA hB

/-- **`eq:eps2`**: the expected sum of the local squared Hellinger distances before the flag is at most
`ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u` (`L_u = u_max - u_min`). -/
theorem V3Claims.integral_roundsBeforeFlag_le
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hn : 1 ≤ n)
    (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hu : uMin ≤ uMax) :
    ∫ x, roundsBeforeFlag σ κc κi n x ∂(finiteHistoryLaw μ κc n) ≤
      εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin)) := by
  set Pc := finiteHistoryLaw μ κc n with hPc
  have hacc := AC.score_accounting hn hu φ C.measurable_φ
  have hint : ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u ≤ ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) := by
    calc ∫⁻ u in Set.Ioc uMin uMax, ∫⁻ z, φ u z ∂q u
        ≤ ∫⁻ _u in Set.Ioc uMin uMax, ENNReal.ofReal (εsc ^ 2) :=
          setLIntegral_mono' measurableSet_Ioc (fun u hu' => C.score_error u ⟨hu'.1.le, hu'.2⟩)
      _ = ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (sq_nonneg εsc)]
  set G : Hist X n → ℝ≥0∞ := fun x => ∑ i : Fin n, (AC.Corr i).indicator
    (AC.roundCost φ i) (frestrictLe₂ (Nat.le_of_lt i.isLt) x) with hG
  have hmeas : ∀ i : ℕ, Measurable (fun y : Hist X i => (AC.Corr i).indicator (AC.roundCost φ i) y) :=
    fun i => AC.measurable_corrCost hu φ C.measurable_φ i
  have hGint : ∫⁻ x, G x ∂Pc ≤ ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) := by
    refine le_trans ?_ (hacc.trans hint)
    simp only [hG]
    have hsum := lintegral_finsetSum' (μ := Pc) (Finset.univ : Finset (Fin n))
      (f := fun (i : Fin n) x => (AC.Corr i).indicator (AC.roundCost φ i)
        (frestrictLe₂ (Nat.le_of_lt i.isLt) x))
      (fun (i : Fin n) _ => ((hmeas i).comp (measurable_frestrictLe₂ (Nat.le_of_lt i.isLt))).aemeasurable)
    rw [hsum]
    have e : ∀ i : Fin n, ∫⁻ x, (AC.Corr i).indicator (AC.roundCost φ i)
        (frestrictLe₂ (Nat.le_of_lt i.isLt) x) ∂Pc =
        ∫⁻ y, (AC.Corr i).indicator (AC.roundCost φ i) y ∂(finiteHistoryLaw μ κc i) := by
      intro i
      rw [← finiteHistoryLaw_map_frestrictLe₂ μ κc (Nat.le_of_lt i.isLt),
        lintegral_map (hmeas i) (measurable_frestrictLe₂ _)]
    simp_rw [e]
    exact le_of_eq (Fin.sum_univ_eq_sum_range (fun i => ∫⁻ y, (AC.Corr i).indicator (AC.roundCost φ i) y
      ∂(finiteHistoryLaw μ κc i)) n)
  have hc1 : ENNReal.ofReal (CA / η) ≠ ∞ := ENNReal.ofReal_ne_top
  have hlint : ∫⁻ x, ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ∂Pc ≤
      ENNReal.ofReal (εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin))) := by
    calc ∫⁻ x, ENNReal.ofReal (roundsBeforeFlag σ κc κi n x) ∂Pc
        ≤ ∫⁻ x, ((ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * G x) ∂Pc :=
          lintegral_mono_ae (by filter_upwards [C.ae_good] with x hx using V3Claims.roundsBeforeFlag_le C haLoc x hx)
      _ = (ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * ∫⁻ x, G x ∂Pc := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ hc1]
      _ ≤ (ENNReal.ofReal εinit + ENNReal.ofReal (W * aLoc)) +
            ENNReal.ofReal (CA / η) * ENNReal.ofReal (εsc ^ 2 * (uMax - uMin)) :=
          add_le_add le_rfl (mul_le_mul' le_rfl hGint)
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
theorem V3Claims.chebyshev
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hNW : W0 < N) :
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
theorem V3Claims.flag_prob_le
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hNW : W0 < N) :
    (finiteHistoryLaw μ κc n).real (flagSet σ n) ≤
      LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W) + V0 / (N - W0) ^ 2 := by
  have hsub : flagSet σ n ⊆ (C.Exc ∪ {x | N < C.Qgood x}) ∪ {x | x ∉ C.Good} := by
    intro x hx
    by_cases hg : x ∈ C.Good
    · left
      have hx' := C.flag_sub x hg hx
      by_cases he : x ∈ C.Exc
      · exact Or.inl he
      · refine Or.inr (C.exh_sub x hg ?_ he)
        rcases hx' with (h | h) | h
        · exact absurd h he
        · exact absurd (C.rej_sub x hg h) he
        · exact h
    · right; exact hg
  have hnull : (finiteHistoryLaw μ κc n).real {x | x ∉ C.Good} = 0 := by
    rw [measureReal_def]
    simp [ae_iff.1 C.ae_good]
  calc (finiteHistoryLaw μ κc n).real (flagSet σ n)
      ≤ (finiteHistoryLaw μ κc n).real ((C.Exc ∪ {x | N < C.Qgood x}) ∪ {x | x ∉ C.Good}) :=
        measureReal_mono hsub
    _ ≤ (finiteHistoryLaw μ κc n).real (C.Exc ∪ {x | N < C.Qgood x}) +
          (finiteHistoryLaw μ κc n).real {x | x ∉ C.Good} := measureReal_union_le _ _
    _ ≤ (finiteHistoryLaw μ κc n).real C.Exc + (finiteHistoryLaw μ κc n).real {x | N < C.Qgood x} := by
        rw [hnull, add_zero]; exact measureReal_union_le _ _
    _ ≤ _ := by
        have h1 := C.claimC
        have h2 := C.chebyshev hNW
        linarith

/-- **`thm:main` from the four claims, before the final arithmetic**: the total variation distance between the output
of the comparison process and the output of the implementation is at most `ε₁ + √(7 ε₂)`, with the flag probability
`ε₁ = LC ε_sc²/η + ξ²/(C W) + V₀/(N - W₀)²` (Claims C and D) and the local errors
`ε₂ = ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u` (Claims A and B). -/
theorem main_tv_le
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx)
    (a : ∀ i, X i) (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hn : 1 ≤ n) (hu : uMin ≤ uMax) (hNW : W0 < N)
    {F : Type*} [MeasurableSpace F] (out : Hist X n → F) (hout : Measurable out) :
    totalVariationDistance ((finiteHistoryLaw μ κc n).map out) ((finiteHistoryLaw μ κi n).map out) ≤
      (LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W) + V0 / (N - W0) ^ 2) +
        Real.sqrt (7 * (εinit + W * aLoc + CA / η * (εsc ^ 2 * (uMax - uMin)))) :=
  hybrid_comparison_map μ a σ hσ κc κi n out hout _ _ (C.flag_prob_le hNW)
    (C.integral_roundsBeforeFlag_le hn hσ haLoc hW hεinit hη hCA hu)


/-- **`thm:main` from the four claims** (`eq:tv-bound`): the output `π̂` of the implementation, the law of the output of
the comparison process being the target `π_δ` (`hcomp`, from `ComparisonRun.terminal_law`), satisfies
`TV(π̂, π_δ) ≤ 5ξ + 4 B ε_sc + 3 n₀ L_c/N`.  See the module header for the arithmetic hypotheses. -/
theorem v3_main_final
    (C : V3Claims AC κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx) (hn : 1 ≤ n)
    (a : ∀ i, X i) (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hu : uMin ≤ uMax)
    {F : Type*} [MeasurableSpace F] (out : Hist X n → F) (hout : Measurable out)
    (πδ : Measure F) [IsProbabilityMeasure πδ] (hcomp : (finiteHistoryLaw μ κc n).map out = πδ)
    (B : ℝ) (hB : 0 ≤ B) (hεsc : 0 ≤ εsc) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hN : 0 < N) (hW0 : 0 ≤ W0)
    (hB1 : LC / η ≤ B ^ 2) (hB2 : CA / η * (uMax - uMin) ≤ B ^ 2)
    (hinit : εinit ≤ ξ ^ 2) (hloc : W * aLoc ≤ ξ ^ 2) (hxW : ξ ^ 2 / (Cx * W) ≤ ξ ^ 2) :
    totalVariationDistance ((finiteHistoryLaw μ κi n).map out) πδ ≤
      5 * ξ + 4 * (B * εsc) + 3 * (n0 * Lc) / N := by
  subst hcomp
  rw [totalVariationDistance_comm]
  have hT1 := totalVariationDistance_le_one ((finiteHistoryLaw μ κc n).map out)
    ((finiteHistoryLaw μ κi n).map out)
  refine final_arith (LCη := LC / η) (CAη := CA / η) (Lu := uMax - uMin) (εinit := εinit)
    (Waloc := W * aLoc) (V0 := V0) (W0 := W0) (M := n0 * Lc) hξ0 hξ1 hB hεsc ?_ hN hT1 hB1 hB2
    hinit hloc C.V0_le C.V0_nonneg ?_ ?_
  · have h := C.W0_le
    have := C.V0_le
    nlinarith [C.V0_nonneg, sq_nonneg (n0 * Lc)]
  · exact C.W0_le
  · intro hWN
    have h := main_tv_le C a hσ haLoc hW hεinit hη hCA hn hu hWN out hout
    refine h.trans ?_
    have e : LC * εsc ^ 2 / η = LC / η * εsc ^ 2 := by ring
    rw [e]
    gcongr

end Proof

end SqrtDiffusion.Algorithm.V3Sampler
