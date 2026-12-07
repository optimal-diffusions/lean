import SqrtDiffusion.Algorithm.V3HeadlineBase

/-!
# `thm:main` and `cor:sqrt` in the existential form of the document

`docs/implementation/V3-headline.md`.

`thm_main_exists` (`top_down_proof.tex`, Theorem `thm:main`): there are a table `T` (the absolute constants), an absolute constant
`C > 0` and absolute exponents `bExp, cExp > 0` such that for every problem data, every complexity parameter, every prior satisfying the
data assumption, every jointly measurable approximate score satisfying the score error assumption, and every cap `N ≥ 1`, the
implementation built from `T` terminates within the cap and `TV(π̂, π_δ) ≤ C [ξ + n₀ 𝔏₀^cExp/N + √(d⋆/n₀) 𝔏₀^bExp ε_sc]`.

`cor_sqrt` (`cor:sqrt`): the same with `n₀ = √d⋆`, and the choices `ξ = ε/(2C)`, `N = ⌈2C √d⋆ 𝔏₀^cExp/ε⌉`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
namespace SqrtDiffusion.Algorithm.V3Headline

open MeasureTheory ProbabilityTheory
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm
  SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
  SqrtDiffusion.Algorithm.V3KL

section Core

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **The headline bound for a table `T`**: `TV(π̂, π_δ) ≤ (5 + 4 C_B)[ξ + n₀ 𝔏₀^{cAbs T}/N + √(d⋆/n₀) 𝔏₀^{bexp} ε_sc]` and
termination within the cap, for every data, schedule, prior, score, cap.  From `main_theorem_v3_wired_with_cap`. -/
theorem headline_core
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N) :
    totalVariationDistance (samplerOutput T data sched prior hmem hm score hscore N) (piDelta T data sched prior) ≤
      (5 + 4 * T.CB) * (data.xi + sched.n0 * L0 data ^ cAbs T / N +
        Real.sqrt (data.dstar / sched.n0) * L0 data ^ T.bexp * εsc) ∧
    TerminatesWithin T data sched prior hmem hm score hscore N := by
  have hSH : SamplerHyp (T.S data sched) prior score := samplerHyp_of T data sched prior hmem hm score hscore
  have hSM : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  obtain ⟨h1, h2, h3⟩ := main_theorem_v3_wired_with_cap T data sched prior hmem hm score εsc hεsc hass hdim N hN
  refine ⟨?_, h2, h3⟩
  refine h1.trans ?_
  show _ ≤ (5 + 4 * T.CB) * (data.xi + sched.n0 * sched.common.L0 ^ cexp T.toEarlyChoiceV3 data sched / N +
    Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc)
  have hCB := T.one_le_CB
  have hξ := data.xi_pos.le
  have hn := sched.n0_pos
  have hL0 := sched.common.one_lt_L0
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h1' : 0 ≤ sched.n0 * sched.common.L0 ^ cexp T.toEarlyChoiceV3 data sched / N := by positivity
  have h2' : 0 ≤ Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc := by positivity
  have e : Bof T.toEarlyChoiceV3 data sched * εsc =
      T.CB * (Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp * εsc) := by
    unfold Bof; ring
  have e2 : 3 * (sched.n0 * Lc T.toEarlyChoiceV3 data sched) / N =
      3 * (sched.n0 * sched.common.L0 ^ cexp T.toEarlyChoiceV3 data sched / N) := by
    unfold Lc; ring
  rw [e, e2]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T.CB - 1) h2']

end Core

/-- **`thm:main`, existential form** (`top_down_proof.tex`, Theorem `thm:main`, `eq:tv-bound`).

There are a table `T` of absolute constants (the sampler is built from it), an absolute constant `C > 0` and absolute exponents
`bExp, cExp > 0` (natural numbers, so that `𝔏₀^bExp` is a power) such that the following holds.  For every problem data (`d ≥ 2`,
`0 < δ ≤ 1`, `0 < ξ < 1/4`, `1 ≤ d⋆ ≤ d`; `ProblemData`), every complexity parameter `√d⋆ ≤ n₀ ≤ d⋆` (`ReferenceSchedule`), every
prior with `E |X₀|² ≤ d` (Assumption data: `hmem`, `hm`), every jointly measurable approximate score with score error
`εsc` in the normalized form at `u_max = -½ log δ` (Assumption score: `hscore`, `hass`), every `dim_δ(π) ≤ d⋆` (`hdim`), and every
cap `N ≥ 1`: the implementation `samplerOutput` (the concrete v3 sampler with corrector `corrKc`, built from `T`) terminates within the
cap `N` on every execution (`TerminatesWithin`: every `IsChain` record sequence and every corrector randomness, and almost surely
under the law of the implementation), and

`TV(π̂, π_δ) ≤ C [ξ + n₀ 𝔏₀^cExp/N + √(d⋆/n₀) 𝔏₀^bExp ε_sc]`,  `𝔏₀ = log(d/(√δ ξ))`.

The constants do not depend on the data: `C = 5 + 4 C_B`, `bExp = bexp`, `cExp = cexp`, and `C_B`, `bexp` are fields of `T`, while `cexp`
(defined through the schedule data) is data independent by `cexp_indep` (`rfl`), so the existential quantifier before the
universal quantifier over the data is legitimate (`cAbs T` is its data-free value). -/
theorem thm_main_exists :
    ∃ (T : EarlyChoiceV3B) (C : ℝ) (bExp cExp : ℕ), 0 < C ∧ 0 < bExp ∧ 0 < cExp ∧
      ∀ (data : ProblemData) (sched : ReferenceSchedule T.c data)
        (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
        (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
        (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
        (εsc : ℝ) (hεsc : 0 ≤ εsc)
        (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
        (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
        (N : ℕ) (hN : 1 ≤ N),
        TerminatesWithin T data sched prior hmem hm score hscore N ∧
        totalVariationDistance (samplerOutput T data sched prior hmem hm score hscore N) (piDelta T data sched prior) ≤
          C * (data.xi + sched.n0 * L0 data ^ cExp / N + Real.sqrt (data.dstar / sched.n0) * L0 data ^ bExp * εsc) := by
  refine ⟨theTable, 5 + 4 * theTable.CB, theTable.bexp, cAbs theTable, by linarith [mainConst_ge theTable],
    bexp_pos _, cAbs_pos _, ?_⟩
  intro data sched prior _ hmem hm score hscore εsc hεsc hass hdim N hN
  obtain ⟨h1, h2⟩ := headline_core theTable data sched prior hmem hm score hscore εsc hεsc hass hdim N hN
  exact ⟨h2, h1⟩

/-- `√(x/√x) = x^{1/4}` (the factor `√(d⋆/n₀)` at `n₀ = √d⋆`). -/
theorem sqrt_div_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) : Real.sqrt (x / Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.div_sqrt, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  norm_num

/-- **`cor:sqrt`, existential form** (`top_down_proof.tex`, Corollary `cor:sqrt`).

There are a table `T`, an absolute constant `C > 0` and absolute exponents `𝗯, 𝗰 > 0` such that for every problem data and every
schedule with `n₀ = √d⋆` (`ReferenceSchedule` with `sqrt_dstar_le := le_rfl`), every prior and approximate score as in
`thm_main_exists` (Assumptions data and score, `dim_δ(π) ≤ d⋆`):

* for every cap `N ≥ 1` the implementation terminates within the cap and
  `TV(π̂, π_δ) ≤ C [ξ + √d⋆ 𝔏₀^𝗰/N + d⋆^{1/4} 𝔏₀^𝗯 ε_sc]`;
* for every `0 < ε < 1` with `ξ = ε/(2C)` (a data with this accuracy parameter) and `N = ⌈2C √d⋆ 𝔏₀^𝗰/ε⌉`: `N ≥ 1`,
  the implementation terminates within the cap `N` on every execution, so with at most `N ≤ 2C √d⋆ 𝔏₀^𝗰/ε + 1 = Õ(√d⋆/ε)` score
  evaluations (`𝔏₀ = log(2C d/(√δ ε))` is the logarithmic factor of the data), and
  `TV(π̂, π_δ) ≤ ε + C d⋆^{1/4} 𝔏₀^𝗯 ε_sc`.

`C`, `𝗯`, `𝗰` are those of `thm_main_exists` (`5 + 4 C_B`, `bexp`, `cexp`).  The hypothesis `ε < 1` is not used by the proof
(the data hypothesis `ξ < 1/4` is part of `ProblemData`); it is the range of the corollary, and it guarantees that data with
`ξ = ε/(2C)` exist (`C ≥ 9`). -/
theorem cor_sqrt :
    ∃ (T : EarlyChoiceV3B) (C : ℝ) (bExp cExp : ℕ), 0 < C ∧ 0 < bExp ∧ 0 < cExp ∧
      ∀ (data : ProblemData) (sched : ReferenceSchedule T.c data), sched.n0 = Real.sqrt data.dstar →
        ∀ (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
        (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
        (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
        (εsc : ℝ) (hεsc : 0 ≤ εsc)
        (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
        (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar),
        (∀ N : ℕ, 1 ≤ N →
          TerminatesWithin T data sched prior hmem hm score hscore N ∧
          totalVariationDistance (samplerOutput T data sched prior hmem hm score hscore N) (piDelta T data sched prior) ≤
            C * (data.xi + Real.sqrt data.dstar * L0 data ^ cExp / N +
              data.dstar ^ (1 / 4 : ℝ) * L0 data ^ bExp * εsc)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → data.xi = ε / (2 * C) →
          ∀ N : ℕ, N = ⌈2 * C * Real.sqrt data.dstar * L0 data ^ cExp / ε⌉₊ →
            1 ≤ N ∧
            (N : ℝ) ≤ 2 * C * Real.sqrt data.dstar * L0 data ^ cExp / ε + 1 ∧
            TerminatesWithin T data sched prior hmem hm score hscore N ∧
            totalVariationDistance (samplerOutput T data sched prior hmem hm score hscore N)
              (piDelta T data sched prior) ≤
              ε + C * data.dstar ^ (1 / 4 : ℝ) * L0 data ^ bExp * εsc) := by
  refine ⟨theTable, 5 + 4 * theTable.CB, theTable.bexp, cAbs theTable, by linarith [mainConst_ge theTable],
    bexp_pos _, cAbs_pos _, ?_⟩
  intro data sched hn0 prior _ hmem hm score hscore εsc hεsc hass hdim
  have hd0 : 0 < data.dstar := lt_of_lt_of_le one_pos data.one_le_dstar
  have hL0 : 1 < L0 data := one_lt_L0 sched
  have hL0' : 0 < L0 data := by linarith
  have hC : 0 < 5 + 4 * theTable.CB := by linarith [mainConst_ge theTable]
  have hsq : 0 < Real.sqrt data.dstar := Real.sqrt_pos.2 hd0
  have key : ∀ N : ℕ, 1 ≤ N →
      TerminatesWithin theTable data sched prior hmem hm score hscore N ∧
      totalVariationDistance (samplerOutput theTable data sched prior hmem hm score hscore N)
        (piDelta theTable data sched prior) ≤
      (5 + 4 * theTable.CB) * (data.xi + Real.sqrt data.dstar * L0 data ^ cAbs theTable / N +
        data.dstar ^ (1 / 4 : ℝ) * L0 data ^ theTable.bexp * εsc) := by
    intro N hN
    obtain ⟨h1, h2⟩ := headline_core theTable data sched prior hmem hm score hscore εsc hεsc hass hdim N hN
    refine ⟨h2, ?_⟩
    rw [hn0, sqrt_div_sqrt_eq_rpow hd0] at h1
    exact h1
  refine ⟨fun N hN => key N hN, ?_⟩
  intro ε hε0 hε1 hξ N hN
  have hA : 0 < 2 * (5 + 4 * theTable.CB) * Real.sqrt data.dstar * L0 data ^ cAbs theTable / ε := by positivity
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hA).ne'
  have hNle : (N : ℝ) ≤ 2 * (5 + 4 * theTable.CB) * Real.sqrt data.dstar * L0 data ^ cAbs theTable / ε + 1 := by
    rw [hN]
    exact (Nat.ceil_lt_add_one hA.le).le
  have hNge : 2 * (5 + 4 * theTable.CB) * Real.sqrt data.dstar * L0 data ^ cAbs theTable / ε ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hterm, hTV⟩ := key N hN1
  refine ⟨hN1, hNle, hterm, hTV.trans ?_⟩
  set C := 5 + 4 * theTable.CB with hCdef
  set A := Real.sqrt data.dstar * L0 data ^ cAbs theTable with hAdef
  have hA2 : C * (A / N) ≤ ε / 2 := by
    have h1 : 2 * C * A ≤ ε * N := by
      have := (div_le_iff₀ hε0).1 hNge
      nlinarith [this]
    rw [← mul_div_assoc, div_le_iff₀ hNpos]
    nlinarith [h1]
  have hxi2 : C * data.xi = ε / 2 := by
    rw [hξ]; field_simp
  have e : C * (data.xi + Real.sqrt data.dstar * L0 data ^ cAbs theTable / N +
      data.dstar ^ (1 / 4 : ℝ) * L0 data ^ theTable.bexp * εsc) =
      C * data.xi + C * (A / N) + C * data.dstar ^ (1 / 4 : ℝ) * L0 data ^ theTable.bexp * εsc := by
    rw [hAdef]; ring
  rw [e]
  linarith

/-- **Data with `ξ = ε/(2C)` exist** for every `d ≥ 2`, `0 < δ ≤ 1`, `1 ≤ d⋆ ≤ d`, `0 < ε < 1` and `C ≥ 9`
(so the second part of `cor_sqrt` is not vacuous). -/
def problemDataOfEps (C : ℝ) (hC : 9 ≤ C) (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (dstar : ℝ) (h1 : 1 ≤ dstar) (h2 : dstar ≤ d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : ProblemData where
  d := d
  delta := δ
  xi := ε / (2 * C)
  dstar := dstar
  two_le_d := hd
  delta_pos := hδ
  delta_le_one := hδ1
  xi_pos := by positivity
  xi_lt_quarter := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  one_le_dstar := h1
  dstar_le_d := h2

theorem problemDataOfEps_xi (C : ℝ) (hC : 9 ≤ C) (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (dstar : ℝ) (h1 : 1 ≤ dstar) (h2 : dstar ≤ d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (problemDataOfEps C hC d hd δ hδ hδ1 dstar h1 h2 ε hε0 hε1).xi = ε / (2 * C) := rfl

end SqrtDiffusion.Algorithm.V3Headline
