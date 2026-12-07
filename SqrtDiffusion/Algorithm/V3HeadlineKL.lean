import SqrtDiffusion.Algorithm.V3HeadlineMain

/-!
# `thm:kl` in the existential form of the document

`docs/implementation/V3-headline.md`.  `thm_kl_exists` (`top_down_proof.tex`, Theorem `thm:kl`): there are a table `T`, an absolute
constant `C` and absolute exponents `𝗯, 𝗰 > 0` such that under `C_H (ξ² + B² ε̄²) ≤ 1/4`, `B = C_B √(d⋆/n₀) 𝔏₀^𝗯`, the run law of
`alg:kl-sampler` (the mixture, with the coin `θ_r`, of the adaptive sampler with the prescribed cap `M_ϖ` and the concrete auxiliary
sampler, with `C_sim = 512`, `C_aux = 16384`) satisfies `KL(π_δ ‖ π̂_KL) ≤ C 𝔏₀ [ξ² + (d⋆/n₀) 𝔏₀^{2𝗯} ε̄²]`, has expected count at most
`C n₀ 𝔏₀^𝗰` and count at most `C d⋆ 𝔏₀^𝗰` on every execution (almost every execution of the run law); with the instrumented counts
`execCalls` of the adaptive branch.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
namespace SqrtDiffusion.Algorithm.V3Headline

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm
  SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
  SqrtDiffusion.Algorithm.V3KL

/-! ### The absolute constants of `thm:kl` (functions of the table only) -/

/-- The absolute constant `C_H = chOf (capConst T) C_M` of the smallness assumption `C_H (ξ² + B² ε̄²) ≤ 1/4`. -/
abbrev klCH (T : EarlyChoiceV3B) : ℝ := chOf (capConst T.toEarlyChoiceV3A) T.CM

/-- The constant `C_u` with `L_u ≤ C_u 𝔏₀` (the scalar `Cu` of `klScalesB`). -/
abbrev klCu (T : EarlyChoiceV3B) : ℝ :=
  (T.c.CT + ((T.c.CL2 : ℕ) : ℝ) + ((T.c.CW : ℕ) : ℝ) + 8) * T.c.CL1

/-- The constant of the KL bound: `C_H (21 + 60 (1 + C_u)) C_B²`. -/
def klC1 (T : EarlyChoiceV3B) : ℝ := klCH T * (21 + 60 * (1 + klCu T)) * T.CB ^ 2

/-- The constant of the expected count. -/
def klC2 (T : EarlyChoiceV3B) : ℝ :=
  (capConst T.toEarlyChoiceV3A * (5 / 2 + T.CM / 2) + auxCountConst (8 * 512) 16384 (klCu T) / 4) *
    (T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1)

/-- The constant of the count on every execution. -/
def klC3 (T : EarlyChoiceV3B) : ℝ :=
  max 4 (auxCountConst (8 * 512) 16384 (klCu T)) * (T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1)

/-- The absolute constant `C` of `thm:kl` (the largest of the three constants). -/
def klC (T : EarlyChoiceV3B) : ℝ := max (klC1 T) (max (klC2 T) (klC3 T))

/-- The exponent `𝗰 = C_{𝔏₂} k + 4` of `thm:kl`, `k = kAbs` (data independent by `kexp_indep`). -/
def klCExp (T : EarlyChoiceV3B) : ℕ := T.c.CL2 * kAbs T + 4

theorem klCExp_pos (T : EarlyChoiceV3B) : 0 < klCExp T := Nat.succ_pos _

theorem klC1_nonneg (T : EarlyChoiceV3B) : 0 ≤ klC1 T := by
  have h1 : 1 ≤ klCH T := one_le_chOf _ _
  have h2 : 0 ≤ klCu T := by
    have := T.c.one_le_CL1
    have := T.c.one_le_CT
    unfold klCu
    positivity
  unfold klC1
  positivity

theorem klC3_pos (T : EarlyChoiceV3B) : 0 < klC3 T := by
  have h1 := T.c.one_le_CL1
  have h2 : (4 : ℝ) ≤ max 4 (auxCountConst (8 * 512) 16384 (klCu T)) := le_max_left _ _
  unfold klC3
  have : 0 < T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1 := by positivity
  positivity

theorem klC_pos (T : EarlyChoiceV3B) : 0 < klC T :=
  lt_of_lt_of_le (klC3_pos T) ((le_max_right _ _).trans' (le_max_right _ _))

theorem klC1_le (T : EarlyChoiceV3B) : klC1 T ≤ klC T := le_max_left _ _
theorem klC2_le (T : EarlyChoiceV3B) : klC2 T ≤ klC T := (le_max_left _ _).trans (le_max_right _ _)
theorem klC3_le (T : EarlyChoiceV3B) : klC3 T ≤ klC T := (le_max_right _ _).trans (le_max_right _ _)

/-! ### The run law of `alg:kl-sampler` for a jointly measurable score -/

section Run

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
  (εsc epsbar : ℝ) (hεsc : 0 ≤ εsc) (hεle : εsc ≤ epsbar)
  (hsmall : klCH T * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * L0 data ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4)

/-- The prescribed cap `M_ϖ` of the adaptive branch. -/
def klCap : ℕ := (klScalesB T data sched epsbar εsc hεsc hεle hsmall).Mvarpi

/-- The coin probability `θ_r` of the auxiliary branch. -/
def klTheta : ℝ := (klScalesB T data sched epsbar εsc hεsc hεle hsmall).theta

include hmem hm hscore in
/-- **The run law of `alg:kl-sampler`** (`klRunLaw` with `C_sim = 512`, `C_aux = 16384`): with probability `θ_r` the auxiliary
sampler, otherwise the adaptive sampler with the cap `M_ϖ`; a law of the output and the number of score evaluations. -/
def klRunOf : Measure (Pt (T.S data sched) × ℕ) :=
  haveI := samplerHyp_of T data sched prior hmem hm score hscore
  haveI : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  klRunLaw T data sched prior hmem hm score 512 16384 (klScalesB T data sched epsbar εsc hεsc hεle hsmall)

include hmem hm hscore in
/-- The law of the recorded history of the adaptive branch (implementation with cap `M_ϖ`, corrector `corrKc`). -/
def klAdaptiveLaw : Measure (RecHist (T.S data sched) (nMax (T.S data sched))) :=
  have hSH := samplerHyp_of T data sched prior hmem hm score hscore
  have hSM : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  capImpl T.toEarlyChoiceV3A data sched prior hmem hm score (klCap T data sched εsc epsbar hεsc hεle hsmall)

include hscore in
/-- The run law of the auxiliary branch. -/
def klAuxOf : Measure (Pt (T.S data sched) × ℕ) :=
  haveI : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  klAuxSampler T data sched score 512 16384 (klScalesB T data sched epsbar εsc hεsc hεle hsmall)

end Run


/-- **`thm:kl`, existential form** (`top_down_proof.tex`, Theorem `thm:kl`, `eq:kl-bound`).

There are a table `T` (the constants `C_B = T.CB`, `C_M`, `C_H = klCH T`, and the sampler are determined by it), an absolute constant
`C > 0` and absolute exponents `𝗯 = T.bexp > 0`, `𝗰 > 0` such that the following holds.  For every problem data, every
`√d⋆ ≤ n₀ ≤ d⋆`, every prior with `E |X₀|² ≤ d`, every jointly measurable approximate score with score error `εsc`, every
`dim_δ(π) ≤ d⋆`, and every `ε̄ ≥ εsc` with `C_H (ξ² + B² ε̄²) ≤ 1/4`, `B = C_B √(d⋆/n₀) 𝔏₀^𝗯`
(`hsmall`), the run law `klRunOf` of `alg:kl-sampler` (the mixture, with the coin `θ_r = klTheta`, of the adaptive sampler with the
prescribed cap `M_ϖ = klCap`, run by the implementation with corrector `corrKc`, and the concrete auxiliary sampler `auxSampler`,
with the free constants `C_sim = 512`, `C_aux = 16384` of the auxiliary sampler fixed) satisfies:

* `klRunOf` is a probability measure;
* `KL(π_δ ‖ π̂_KL) ≤ C 𝔏₀ [ξ² + (d⋆/n₀) 𝔏₀^{2𝗯} ε̄²]` (`π̂_KL` is `output (klRunOf …)`);
* `expectedCount (klRunOf …) ≤ C n₀ 𝔏₀^𝗰` and `CountLE (klRunOf …) (C d⋆ 𝔏₀^𝗰)` (almost every execution of the run law);
  in the run law the adaptive branch records the reserved count `⌊A_loc Q⌋ ≤ M_ϖ`;
* **instrumented counts** (`thm_kl_v3_instrumented`): for every internal randomness `ω` of the corrector programs `corrCP`
  (`corrCP.kernel = corrKc`) and almost every recorded history of the adaptive branch, the actual number of score evaluations
  `execCalls` of the adaptive branch is at most `C d⋆ 𝔏₀^𝗰`; the auxiliary branch (`auxCalls`, the length of the score program
  trace) makes at most `C d⋆ 𝔏₀^𝗰` evaluations almost surely; and for every joint law `μ` of the recorded history and the
  internal randomness whose history marginal is `klAdaptiveLaw`, the expected number of actual score evaluations
  `(1 - θ_r) E_μ execCalls + θ_r E auxCalls` is at most `C n₀ 𝔏₀^𝗰`.

The constants are those of the table: `C = klC T = max (klC1 T) (klC2 T) (klC3 T)` (`klC1 = C_H (21 + 60 (1 + C_u)) C_B²`),
`𝗰 = C_{𝔏₂} k + 4` with `k = kexp`, which is data independent by `kexp_indep` (`rfl`; `kAbs T` is its data-free value).  The
statement is about the run-law model, which presupposes that both branches terminate; the termination of both branches at the
KL cap is the companion theorem `thm_kl_exists_terminates` (the adaptive branch: `TerminatesWithin` at the cap `M_ϖ = klCap`; the
auxiliary branch: the every-seed bound on the evaluations per interval, with a fixed number `M_aux` of intervals). -/
theorem thm_kl_exists :
    ∃ (T : EarlyChoiceV3B) (C : ℝ) (bExp cExp : ℕ), bExp = T.bexp ∧ 0 < C ∧ 0 < bExp ∧ 0 < cExp ∧
      1 ≤ T.CB ∧ 1 ≤ klCH T ∧
      ∀ (data : ProblemData) (sched : ReferenceSchedule T.c data)
        (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
        (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
        (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
        (εsc : ℝ) (hεsc : 0 ≤ εsc)
        (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
        (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
        (epsbar : ℝ) (hεle : εsc ≤ epsbar)
        (hsmall : klCH T * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * L0 data ^ T.bexp) ^ 2 *
          epsbar ^ 2) ≤ 1 / 4),
        IsProbabilityMeasure (klRunOf T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall) ∧
        klDiv (piDelta T data sched prior)
            (V3KL.output (klRunOf T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall)) ≤
          ENNReal.ofReal (C * L0 data * (data.xi ^ 2 + data.dstar / sched.n0 * L0 data ^ (2 * bExp) * epsbar ^ 2)) ∧
        expectedCount (klRunOf T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall) ≤
          ENNReal.ofReal (C * sched.n0 * L0 data ^ cExp) ∧
        CountLE (klRunOf T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall)
          (C * data.dstar * L0 data ^ cExp) ∧
        (∀ᵐ x ∂(klAdaptiveLaw T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall),
          ∀ ω : ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω,
            ((execCalls score (klCap T data sched εsc epsbar hεsc hεle hsmall)
              (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) (rr x) ω
              (nMax (T.S data sched)) : ℕ) : ℝ) ≤ C * data.dstar * L0 data ^ cExp) ∧
        CountLE (klAuxOf T data sched score hscore εsc epsbar hεsc hεle hsmall) (C * data.dstar * L0 data ^ cExp) ∧
        (∀ μ : Measure (RecHist (T.S data sched) (nMax (T.S data sched)) ×
            (ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).Ω)),
          μ.map Prod.fst = klAdaptiveLaw T data sched prior hmem hm score hscore εsc epsbar hεsc hεle hsmall →
          ENNReal.ofReal (1 - klTheta T data sched εsc epsbar hεsc hεle hsmall) *
              ∫⁻ p, (execCalls score (klCap T data sched εsc epsbar hεsc hεle hsmall)
                (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) (rr p.1) p.2
                (nMax (T.S data sched)) : ℝ≥0∞) ∂μ +
            ENNReal.ofReal (klTheta T data sched εsc epsbar hεsc hεle hsmall) *
              expectedCount (klAuxOf T data sched score hscore εsc epsbar hεsc hεle hsmall) ≤
          ENNReal.ofReal (C * sched.n0 * L0 data ^ cExp)) := by
  refine ⟨theTable, klC theTable, theTable.bexp, klCExp theTable, rfl, klC_pos _, bexp_pos _,
    klCExp_pos _, theTable.one_le_CB, one_le_chOf _ _, ?_⟩
  intro data sched prior _ hmem hm score hscore εsc hεsc hass hdim epsbar hεle hsmall
  have hSH := samplerHyp_of theTable data sched prior hmem hm score hscore
  have hSM : ScoreMeasurable (theTable.S data sched) score := ⟨hscore⟩
  have hmain := thm_kl_v3 theTable data sched prior hmem hm score εsc hεsc hass hdim epsbar hεle hsmall 512 16384
    (by norm_num) (by norm_num)
  have hinst := thm_kl_v3_instrumented theTable data sched prior hmem hm score εsc hεsc hass hdim epsbar hεle hsmall
    512 16384 (by norm_num) (by norm_num)
  obtain ⟨hprob, hkl, hexp, hcnt⟩ := hmain
  obtain ⟨hi1, hi2, hi3⟩ := hinst
  have hL0 : 1 < L0 data := one_lt_L0 sched
  have hL0' : 0 < L0 data := by linarith
  have hn := sched.n0_pos
  have hd0 : 0 < data.dstar := lt_of_lt_of_le one_pos data.one_le_dstar
  have hC1 := klC1_le theTable
  have hC2 := klC2_le theTable
  have hC3 := klC3_le theTable
  have hLc : 0 ≤ L0 data ^ klCExp theTable := pow_nonneg hL0'.le _
  have hX : 0 ≤ data.xi ^ 2 + data.dstar / sched.n0 * L0 data ^ (2 * theTable.bexp) * epsbar ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (div_nonneg hd0.le hn.le) (pow_nonneg hL0'.le _)) (sq_nonneg _))
  -- the three bounds with the common constant
  have hKL : klC1 theTable * L0 data *
      (data.xi ^ 2 + data.dstar / sched.n0 * L0 data ^ (2 * theTable.bexp) * epsbar ^ 2) ≤
      klC theTable * L0 data *
      (data.xi ^ 2 + data.dstar / sched.n0 * L0 data ^ (2 * theTable.bexp) * epsbar ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hL0'.le) hX
  have hEx : klC2 theTable * sched.n0 * L0 data ^ klCExp theTable ≤
      klC theTable * sched.n0 * L0 data ^ klCExp theTable :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hn.le) hLc
  have hCn : klC3 theTable * data.dstar * L0 data ^ klCExp theTable ≤
      klC theTable * data.dstar * L0 data ^ klCExp theTable :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hd0.le) hLc
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
    exact hKL
  · refine hexp.trans (ENNReal.ofReal_le_ofReal ?_)
    exact hEx
  · exact hcnt.mono hCn
  · filter_upwards [hi1] with x hx ω
    exact (hx ω).trans hCn
  · exact hi2.mono hCn
  · intro μ hμ
    refine (hi3 μ hμ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hEx

open V3KL.Aux in
/-- `M_aux (1 + k M) ≤ auxCountBound (8C) R L_u ε` (every seed): the total number of score evaluations of the `M_aux` intervals of the
auxiliary sampler, with the per-interval bound `auxCalls_le`. -/
theorem aux_total_le (C R Lu ε : ℝ) (hC : 512 ≤ C) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1) :
    auxM Lu * (1 + ((auxK C R Lu ε * auxMd C R Lu ε : ℕ) : ℝ)) ≤ auxCountBound (8 * C) R Lu ε := by
  have hM1 := one_le_auxM Lu
  have hM0 := auxM_pos Lu
  have hh0 : 0 < auxH Lu := div_pos hLu hM0
  have hh1 : auxH Lu ≤ 1 := by unfold auxH; rw [div_le_one hM0]; exact le_auxM Lu
  have hεs0 : 0 < auxEps Lu ε := by unfold auxEps; positivity
  have hεs1 : auxEps Lu ε < 1 / 4 := by
    unfold auxEps
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb := calls_le_perInterval C R (auxH Lu) (auxEps Lu ε) hC hh0 hh1 hεs0 hεs1
  unfold auxCountBound auxP
  apply mul_le_mul_of_nonneg_left _ hM0.le
  have h2 : ((auxK C R Lu ε * auxMd C R Lu ε : ℕ) : ℝ) ≤ _ := hb
  simp only [auxH, auxEps] at h2
  linarith

theorem one_le_klCap (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)
    (εsc epsbar : ℝ) (hεsc : 0 ≤ εsc) (hεle : εsc ≤ epsbar)
    (hsmall : klCH T * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * L0 data ^ T.bexp) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4) :
    1 ≤ klCap T data sched εsc epsbar hεsc hεle hsmall := by
  set sc := klScalesB T data sched epsbar εsc hεsc hεle hsmall
  unfold klCap KLScales.Mvarpi
  refine le_min sc.one_le_W (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ?_).ne')
  exact add_pos_of_nonneg_of_pos sc.W0_nonneg
    (mul_pos sc.CM_pos (Real.sqrt_pos.2 (div_pos sc.V0_pos sc.varpi_pos)))

open V3KL.Aux in
/-- **Termination of both branches of `alg:kl-sampler` at the KL cap** (companion of `thm_kl_exists`; for every table `T`, in
particular `theTable`, with the constants `klC T`, `klCExp T` of `thm_kl_exists`).  Under the hypotheses of `thm_kl_exists`:

* `1 ≤ M_ϖ` (`klCap`);
* the adaptive branch terminates within the cap `M_ϖ` on every execution: `TerminatesWithin` at `N = M_ϖ` (every `IsChain` record
  sequence and every corrector randomness, and almost surely under the law of the implementation), by `headline_core`;
* the auxiliary branch has a fixed number `M_aux = auxM L_u = max 1 ⌈L_u⌉` of intervals, each a finite score program: for every seed
  the interval makes at most `1 + k M` score evaluations (`auxCalls_le`), so every execution makes at most
  `M_aux (1 + k M) ≤ C d⋆ 𝔏₀^𝗰` evaluations (`aux_total_le`, `auxCount_le`).
Here `R = √(R_aux²)`, `R_aux² = C_aux [d⋆ + 1 + log((1 + L_u)/ε_H)]`, `C_aux = 16384`, `C_sim = 512`. -/
theorem thm_kl_exists_terminates (T : EarlyChoiceV3B)
    (data : ProblemData) (sched : ReferenceSchedule T.c data)
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score))
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (epsbar : ℝ) (hεle : εsc ≤ epsbar)
    (hsmall : klCH T * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * L0 data ^ T.bexp) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4) :
    let sc := klScalesB T data sched epsbar εsc hεsc hεle hsmall
    1 ≤ klCap T data sched εsc epsbar hεsc hεle hsmall ∧
    TerminatesWithin T data sched prior hmem hm score hscore (klCap T data sched εsc epsbar hεsc hεle hsmall) ∧
    (∀ v : AuxSeed data.d 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH,
      auxCalls 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH v ≤
        1 + auxK 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH *
          auxMd 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH) ∧
    auxM sc.Lu * (1 + ((auxK 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH *
        auxMd 512 (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH : ℕ) : ℝ)) ≤
      klC T * data.dstar * L0 data ^ klCExp T := by
  intro sc
  have hcap := one_le_klCap T data sched εsc epsbar hεsc hεle hsmall
  refine ⟨hcap, (headline_core T data sched prior hmem hm score hscore εsc hεsc hass hdim _ hcap).2,
    fun v => auxCalls_le _ _ _ _ v, ?_⟩
  have hε0 := sc.epsH_pos
  have hε1 : sc.epsH < 1 := by linarith [sc.epsH_le]
  have hLu0 : 0 < sc.Lu := sub_pos.2 sched.common.uMin_lt_uMax
  refine (aux_total_le 512 _ sc.Lu sc.epsH le_rfl hLu0 hε0 hε1).trans ?_
  have hC : (1 : ℝ) ≤ 8 * 512 := by norm_num
  have hNaux : auxCountBound (8 * 512) (Real.sqrt (auxRadiusSq 16384 sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH ≤
      auxCountConst (8 * 512) 16384 sc.Cu * sc.dstar * sc.L0 ^ 4 :=
    auxCount_le hC (by norm_num) sc.Cu_nonneg (by norm_num : (0 : ℝ) ≤ 2) sc.one_le_dstar sc.one_le_L0
      sc.log_dstar_le sc.Lu_nonneg sc.Lu_le hε0 hε1 sc.neg_log_epsH_le
  refine hNaux.trans ?_
  have hL1 := sc.one_le_L0
  have hL0d : 1 < L0 data := one_lt_L0 sched
  have hd0 : 0 < data.dstar := lt_of_lt_of_le one_pos data.one_le_dstar
  have hCL1 : 0 ≤ T.c.CL1 ^ (T.c.CL2 * kAbs T) := pow_nonneg (by linarith [T.c.one_le_CL1]) _
  have hpos : 0 < T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1 := by linarith
  have hK : auxCountConst (8 * 512) 16384 (klCu T) * (T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1) ≤ klC T := by
    have h1 : auxCountConst (8 * 512) 16384 (klCu T) ≤ max 4 (auxCountConst (8 * 512) 16384 (klCu T)) :=
      le_max_right _ _
    have h2 := klC3_le T
    unfold klC3 at h2
    exact (mul_le_mul_of_nonneg_right h1 hpos.le).trans h2
  have hL4 : sc.L0 ^ 4 ≤ (T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1) * L0 data ^ klCExp T := by
    have : sc.L0 ^ 4 ≤ L0 data ^ klCExp T :=
      pow_le_pow_right₀ hL1 (by unfold klCExp; omega)
    have hLc : 0 ≤ L0 data ^ klCExp T := pow_nonneg (by linarith [hL0d]) _
    nlinarith [mul_nonneg hCL1 hLc]
  show auxCountConst (8 * 512) 16384 (klCu T) * data.dstar * sc.L0 ^ 4 ≤ _
  have hKc : 0 ≤ auxCountConst (8 * 512) 16384 (klCu T) :=
    auxCountConst_nonneg (C := 8 * 512) (Caux := 16384) (Cu := klCu T) (by norm_num) (by norm_num) sc.Cu_nonneg
  calc auxCountConst (8 * 512) 16384 (klCu T) * data.dstar * sc.L0 ^ 4
      ≤ auxCountConst (8 * 512) 16384 (klCu T) * data.dstar *
        ((T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1) * L0 data ^ klCExp T) :=
        mul_le_mul_of_nonneg_left hL4 (mul_nonneg hKc hd0.le)
    _ = (auxCountConst (8 * 512) 16384 (klCu T) * (T.c.CL1 ^ (T.c.CL2 * kAbs T) + 1)) * data.dstar *
        L0 data ^ klCExp T := by ring
    _ ≤ klC T * data.dstar * L0 data ^ klCExp T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hd0.le) (pow_nonneg (by linarith [hL0d]) _)

end SqrtDiffusion.Algorithm.V3Headline
