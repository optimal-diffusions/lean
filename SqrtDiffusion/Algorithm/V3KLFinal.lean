import SqrtDiffusion.Algorithm.V3KLAuxFinal
import SqrtDiffusion.Algorithm.V3KLCap
import SqrtDiffusion.Algorithm.V3ClaimAWireCallsMain

/-! # `thm:kl` for the concrete v3 sampler and the concrete auxiliary sampler
(`top_down_proof.tex`, Theorem `thm:kl`, Sections 3.6 and 8)

`docs/implementation/V3-kl-final.md`.

`thm_kl_v3` is `V3Arith.thm_kl_of_table` with

* `hA := hellingerCap_v3_table` (`V3KLCap`: `prop:hellinger-cap` for the run laws `capRun` of the implementation
  `kap … M … false` with the wired corrector `corrKc`),
* `hS := auxiliary_kl_v3_epsH` (`V3KLAuxFinal`: `prop:auxiliary-kl` for the concrete auxiliary sampler `auxSampler`),

and `hκ₀` the initialization bound `KL(q_{u_min} ‖ N(0, I)) ≤ ξ²/(2 C_T W) ≤ ξ²`
(`Execution.klDiv_initialization_original_coefficient`).  The run law of `alg:kl-sampler` is `klRunLaw`, the mixture
`probabilityMixture (capRun M_ϖ) auxSampler θ_r`.

`thm_kl_v3_instrumented` ties the count of the adaptive branch to the instrumented number of score evaluations
(`V3Sampler.execCalls`) of the implementation with the wired corrector programs `corrCP` (`corrCP_kernel : corrCP.kernel = corrKc`):
on almost every recorded history and every internal randomness of the corrector calls the number of evaluations is at most the
reserved count `⌊A_loc Q⌋ ≤ M_ϖ` (`execCalls_le_reserved`), hence the expected instrumented number of evaluations is bounded
by the same quantity as the reserved count, for every joint law of (history, internal randomness) with the history marginal of the
implementation.  The auxiliary branch counts the length of the score program trace (`auxCalls`, `V3KL.Aux.auxStep`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set InformationTheory
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3KL

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Parameters.V3Arith
  SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3Sampler
  SqrtDiffusion.Algorithm.V3ClaimAWire

/-- The law of the output of the auxiliary sampler's target: `(√δ •)_* q_{u_max} = law(X₀ + √δ G)` for `u_max = -½ log δ`. -/
theorem outputLaw_map_smul_eq {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {δ umax : ℝ} (hδ : 0 < δ) (humax : umax = -Real.log δ / 2) :
    (Channel.outputLaw prior umax).map (fun x => Real.sqrt δ • x) =
      (prior.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map (fun q => q.1 + Real.sqrt δ • q.2) := by
  unfold Channel.outputLaw Channel.scaledOutput
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : Real.sqrt δ * Real.exp umax = 1 := by
    have hs : Real.sqrt δ = Real.exp (Real.log δ / 2) := by
      rw [← Real.log_sqrt hδ.le, Real.exp_log (Real.sqrt_pos.2 hδ)]
    rw [hs, ← Real.exp_add, humax, show Real.log δ / 2 + -Real.log δ / 2 = 0 by ring]
    simp
  congr 1
  funext q
  simp only [Function.comp, smul_add, smul_smul, h1, one_smul]

section Final

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
  [hSH : SamplerHyp (T.S data sched) prior score] [hSM : ScoreMeasurable (T.S data sched) score]

/-- The scalar data of `thm:kl` for the table, with `C_H = chOf (capConst T) C_M` (`C₁ = C₂ = capConst T`). -/
abbrev klScalesB (epsbar εsc : ℝ) (hεsc : 0 ≤ εsc) (hεle : εsc ≤ epsbar)
    (hsmall : chOf (capConst T.toEarlyChoiceV3A) T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) *
      sched.common.L0 ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4) : KLScales :=
  klScalesOfTable T.toEarlyChoiceV3 data sched epsbar εsc (chOf (capConst T.toEarlyChoiceV3A) T.CM) hεsc hεle
    (one_le_chOf _ _) hsmall

/-- **The concrete auxiliary sampler of `alg:kl-sampler`** at accuracy `ε_H` (`auxSampler` with `u_min` and the radius
`R_aux² = C_aux[d⋆ + 1 + log((1 + L_u)/ε_H)]`). -/
def klAuxSampler (Csim Caux : ℝ) (sc : KLScales) : ProbabilityMeasure (Pt (T.S data sched) × ℕ) :=
  Aux.auxSampler score hSM.hscore data.delta Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu sc.epsH))
    sched.common.uMin sc.Lu sc.epsH

/-- **The run law of `alg:kl-sampler`**: the coin of probability `θ_r` selects the auxiliary sampler, otherwise the
adaptive sampler with the cap `M_ϖ`. -/
def klRunLaw (Csim Caux : ℝ) (sc : KLScales) : Measure (Pt (T.S data sched) × ℕ) :=
  probabilityMixture
    (capRun T.toEarlyChoiceV3A data sched prior hmem hm score sc.Mvarpi : Measure (Pt (T.S data sched) × ℕ))
    (klAuxSampler T data sched score Csim Caux sc : Measure (Pt (T.S data sched) × ℕ)) sc.theta

include hmem hm in
/-- The initialization bound: `KL(q_{u_min} ‖ N(0, I)) ≤ ξ²`. -/
theorem klDiv_init_le_xi_sq :
    klDiv (Channel.outputLaw prior sched.common.uMin) (stdGaussian (Pt (T.S data sched))) ≤
      ENNReal.ofReal (data.xi ^ 2) := by
  exact (@Execution.klDiv_initialization_original_coefficient sched.common prior ‹IsProbabilityMeasure prior›
    hmem hm).trans
    (initialization_le_xi_sq sched.common)

include hmem hm in
/-- The statement `prop:auxiliary-kl` for the concrete auxiliary sampler, for the target `law(X₀ + √δ G)`. -/
theorem auxStatement_v3 (εsc epsbar : ℝ) (hεsc : 0 ≤ εsc) (hεle : εsc ≤ epsbar)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (hsmall : chOf (capConst T.toEarlyChoiceV3A) T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) *
      sched.common.L0 ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4)
    (Csim Caux : ℝ) (hCsim : 512 ≤ Csim) (hCaux : 16384 ≤ Caux) :
    AuxSamplerStatement (targetLaw T.toEarlyChoiceV3A data sched prior)
      (klAuxSampler T data sched score Csim Caux
        (klScalesB T data sched epsbar εsc hεsc hεle hsmall))
      (klDiv (Channel.outputLaw prior sched.common.uMin) (stdGaussian (Pt (T.S data sched))))
      (klScalesB T data sched epsbar εsc hεsc hεle hsmall) (8 * Csim) Caux 60
      (klScalesB T data sched epsbar εsc hεsc hεle hsmall).epsH := by
  have hD := lintegral_sq_le prior hmem _ hm
  have hδ : 0 < data.delta := data.delta_pos
  have humax : sched.common.uMax = -Real.log data.delta / 2 := by
    unfold Parameters.Common.uMax
    show -(1 / 2) * Real.log data.delta = _
    ring
  have hLu0 : 0 < (klScalesB T data sched epsbar εsc hεsc hεle hsmall).Lu :=
    sub_pos.2 sched.common.uMin_lt_uMax
  have hsc : ∀ t ∈ Icc sched.common.uMin sched.common.uMax,
      ∫⁻ x, ENNReal.ofReal (Aux.scoreErr prior score t x ^ 2) ∂(Channel.outputLaw prior t) ≤
        ENNReal.ofReal ((klScalesB T data sched epsbar εsc hεsc hεle hsmall).epsSc ^ 2) := by
    intro t ht
    exact hass t (by rw [← humax]; exact ht.2)
  have h := @Aux.auxiliary_kl_v3_epsH data.d prior ‹IsProbabilityMeasure prior› (data.d : ℝ) (Nat.cast_nonneg _) hD
    score hSM.hscore (klScalesB T data sched epsbar εsc hεsc hεle hsmall) sched.common.uMin sched.common.uMax
    data.delta Csim Caux rfl hLu0 hδ humax hdim hsc hCsim hCaux
  have e : targetLaw T.toEarlyChoiceV3A data sched prior =
      (Channel.outputLaw prior sched.common.uMax).map (fun x => Real.sqrt data.delta • x) :=
    (outputLaw_map_smul_eq prior hδ humax).symm
  rw [e]
  exact h

/-- The constant `C n₀ 𝔏₀^c` of the expected number of score evaluations in `thm_kl_v3`
(`c = C_{𝔏₂} k + 4`, `k = kexp`). -/
def klExpectedBound (Csim Caux : ℝ) (sc : KLScales) : ℝ :=
  (capConst T.toEarlyChoiceV3A * (5 / 2 + T.CM / 2) + auxCountConst (8 * Csim) Caux sc.Cu / 4) *
    (T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) * sched.n0 *
    sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4)

/-- The constant `C d⋆ 𝔏₀^c` of the number of score evaluations on every execution in `thm_kl_v3`. -/
def klCountBound (Csim Caux : ℝ) (sc : KLScales) : ℝ :=
  max 4 (auxCountConst (8 * Csim) Caux sc.Cu) *
    (T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) * data.dstar *
    sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4)

/-- **`thm:kl` for the concrete v3 sampler and the concrete auxiliary sampler** (`thm_kl_of_table` with
`hA := hellingerCap_v3_table`, `hS := auxStatement_v3`).

Hypotheses: Assumptions data and score as in `main_theorem_v3_wired` (`SamplerHyp`, `ScoreMeasurable`, finite second moment, score
error assumption at `u_max`), `dim_δ(π) ≤ d⋆`, `ε̄ ≥ ε_sc`, the smallness `C_H(ξ² + B² ε̄²) ≤ 1/4` with the table's
`C_H = chOf (capConst T) C_M`, and the constants `C_sim ≥ 512`, `C_aux ≥ 16384` of the auxiliary sampler.

Conclusions for `run = klRunLaw` (mixture of `capRun` with cap `M_ϖ` and the auxiliary sampler with probability `θ_r`), with
`Λ = 𝔏₂^k`, `k = kexp T data sched` and `c = C_{𝔏₂} k + 4`:

* `run` is a probability measure;
* `KL(π_δ ‖ π̂_KL) ≤ C 𝔏₀ [ξ² + (d⋆/n₀) 𝔏₀^{2𝗯} ε̄²]`, `C = C_H (21 + 60 (1 + C_u)) C_B²`;
* the expected count is at most `C n₀ 𝔏₀^c`;
* the count is at most `C d⋆ 𝔏₀^c` on almost every execution. -/
theorem thm_kl_v3 (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (epsbar : ℝ) (hεle : εsc ≤ epsbar)
    (hsmall : chOf (capConst T.toEarlyChoiceV3A) T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) *
      sched.common.L0 ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4)
    (Csim Caux : ℝ) (hCsim : 512 ≤ Csim) (hCaux : 16384 ≤ Caux) :
    let sc := klScalesB T data sched epsbar εsc hεsc hεle hsmall
    let run := klRunLaw T data sched prior hmem hm score Csim Caux sc
    IsProbabilityMeasure run ∧
      klDiv (targetLaw T.toEarlyChoiceV3A data sched prior) (output run) ≤
        ENNReal.ofReal ((chOf (capConst T.toEarlyChoiceV3A) T.CM * (21 + 60 * (1 + sc.Cu)) * T.CB ^ 2) *
          sched.common.L0 * (data.xi ^ 2 + data.dstar / sched.n0 * sched.common.L0 ^ (2 * T.bexp) * epsbar ^ 2)) ∧
      expectedCount run ≤ ENNReal.ofReal (klExpectedBound T data sched Csim Caux sc) ∧
      CountLE run (klCountBound T data sched Csim Caux sc) := by
  intro sc run
  have hκ0 := klDiv_init_le_xi_sq T data sched prior hmem hm
  have hA := hellingerCap_v3_table T.toEarlyChoiceV3A data sched prior hmem hm score εsc hεsc hass hdim epsbar hεle
    hsmall
  have hS := auxStatement_v3 T data sched prior hmem hm score εsc epsbar hεsc hεle hass hdim hsmall Csim Caux hCsim hCaux
  have hCsim' : (1 : ℝ) ≤ 8 * Csim := by linarith
  exact thm_kl_of_table T.toEarlyChoiceV3 data sched epsbar εsc hεsc hεle hsmall
    (targetLaw T.toEarlyChoiceV3A data sched prior) _ hκ0 (capConst_nonneg T.toEarlyChoiceV3A)
    (capConst_nonneg T.toEarlyChoiceV3A) hCsim' (by linarith) (by norm_num)
    (capRun T.toEarlyChoiceV3A data sched prior hmem hm score) hA
    (klAuxSampler T data sched score Csim Caux
      (klScalesB T data sched epsbar εsc hεsc hεle hsmall)) hS

/-! ### The instrumented number of score evaluations -/

/-- The corrector programs of the table: `corrCP` (`corrCP_kernel : corrCP.kernel = corrKc`). -/
abbrev klCP : CorrectorProgs (T.S data sched) score (Bcorr T.toEarlyChoiceV3A data sched) :=
  corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hSM.hscore

include hmem hm in
/-- **The instrumented count of the adaptive branch is at most the reserved count, which is at most the cap.**  Almost surely
for the recorded history of the implementation with cap `M`, and for every internal randomness `ω` of the corrector calls: the
number of score evaluations `execCalls` (the lengths of the traces of the predictor-and-tests programs and of the corrector
programs `corrCP`) is at most `𝒬 = ⌊A_loc Q⌋ ≤ M` (`execCalls_le_reserved`, `hAloc_of_table`, the budget rule). -/
theorem ae_execCalls_le_reservedCount (M : ℕ) :
    ∀ᵐ x ∂(capImpl T.toEarlyChoiceV3A data sched prior hmem hm score M),
      ∀ ω : ℕ → (klCP T data sched score).Ω,
        execCalls score M (klCP T data sched score) (rr x) ω (nMax (T.S data sched)) ≤
          reservedCount (T.S data sched) x ∧ reservedCount (T.S data sched) x ≤ M := by
  have hn : 1 ≤ nMax (T.S data sched) := by unfold nMax; omega
  filter_upwards [ae_isChain_impl (prior := prior) (score := score) (N := M)
      (capTF T.toEarlyChoiceV3A data sched prior hmem hm) (corrKc T.toEarlyChoiceV3A data sched score),
    ae_reservedCount_le_cap_impl (prior := prior) (score := score) (N := M)
      (capTF T.toEarlyChoiceV3A data sched prior hmem hm) (corrKc T.toEarlyChoiceV3A data sched score)]
    with x hx hres ω
  refine ⟨?_, hres⟩
  have h := execCalls_le_reserved (cp := klCP T data sched score) (hAloc_of_table T data sched) hx ω hn le_rfl
  unfold reservedCount
  rw [lastRec_eq_rr]
  exact Nat.le_floor h

include hmem hm in
/-- **Expected instrumented count of the adaptive branch.**  For every joint law `μ` of the recorded history and the internal
randomness of the corrector calls whose history marginal is the law of the implementation with cap `M` (for instance the product
with the law of the internal randomness), the expected number of score evaluations is at most the expected reserved count
`expectedCount (capRunLaw M)` bounded in `hellingerCap_v3`. -/
theorem lintegral_execCalls_le (M : ℕ)
    (μ : Measure (RecHist (T.S data sched) (nMax (T.S data sched)) × (ℕ → (klCP T data sched score).Ω)))
    (hμ : μ.map Prod.fst = capImpl T.toEarlyChoiceV3A data sched prior hmem hm score M) :
    ∫⁻ p, (execCalls score M (klCP T data sched score) (rr p.1) p.2 (nMax (T.S data sched)) : ℝ≥0∞) ∂μ ≤
      expectedCount (capRunLaw T.toEarlyChoiceV3A data sched prior hmem hm score M) := by
  have hae := ae_of_ae_map (measurable_fst.aemeasurable (μ := μ))
    (hμ ▸ ae_execCalls_le_reservedCount T data sched prior hmem hm score M)
  have hres : Measurable (fun x : RecHist (T.S data sched) (nMax (T.S data sched)) =>
      (reservedCount (T.S data sched) x : ℝ≥0∞)) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp measurable_reservedCount
  have e : expectedCount (capRunLaw T.toEarlyChoiceV3A data sched prior hmem hm score M) =
      ∫⁻ p, (reservedCount (T.S data sched) p.1 : ℝ≥0∞) ∂μ := by
    unfold expectedCount capRunLaw
    have h1 : Measurable (fun ω : Pt (T.S data sched) × ℕ => (ω.2 : ℝ≥0∞)) :=
      (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp measurable_snd
    rw [lintegral_map h1 (measurable_capRun T.toEarlyChoiceV3A data sched),
      ← lintegral_map hres measurable_fst (μ := μ), hμ]
  rw [e]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with p hp
  exact_mod_cast (hp p.2).1


/-- **`thm:kl` with instrumented evaluation counts** (`thm_kl_v3`, the statements about the number of score evaluations).

Let `μ` be any joint law of the recorded history of the implementation with cap `M_ϖ` and of the internal randomness of the
corrector calls (`klCP`, with `corrCP.kernel = corrKc`), with history marginal `capImpl M_ϖ`.  Then:

* the number of score evaluations `execCalls` of the adaptive branch is at most `C d⋆ 𝔏₀^c` almost surely and for every internal
  randomness (it is at most `⌊A_loc Q⌋ ≤ M_ϖ`);
* the auxiliary branch makes at most `C d⋆ 𝔏₀^c` evaluations on almost every execution (`auxCalls` is the length of the trace
  of the score program of the sampler);
* the expected number of score evaluations of `alg:kl-sampler`, `(1 - θ_r) E_μ execCalls + θ_r E auxCalls`, is at most
  `C n₀ 𝔏₀^c`. -/
theorem thm_kl_v3_instrumented (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (epsbar : ℝ) (hεle : εsc ≤ epsbar)
    (hsmall : chOf (capConst T.toEarlyChoiceV3A) T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) *
      sched.common.L0 ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4)
    (Csim Caux : ℝ) (hCsim : 512 ≤ Csim) (hCaux : 16384 ≤ Caux) :
    let sc := klScalesB T data sched epsbar εsc hεsc hεle hsmall
    (∀ᵐ x ∂(capImpl T.toEarlyChoiceV3A data sched prior hmem hm score sc.Mvarpi),
      ∀ ω : ℕ → (klCP T data sched score).Ω,
        ((execCalls score sc.Mvarpi (klCP T data sched score) (rr x) ω (nMax (T.S data sched)) : ℕ) : ℝ) ≤
          klCountBound T data sched Csim Caux sc) ∧
    CountLE (klAuxSampler T data sched score Csim Caux sc : Measure (Pt (T.S data sched) × ℕ))
      (klCountBound T data sched Csim Caux sc) ∧
    ∀ μ : Measure (RecHist (T.S data sched) (nMax (T.S data sched)) × (ℕ → (klCP T data sched score).Ω)),
      μ.map Prod.fst = capImpl T.toEarlyChoiceV3A data sched prior hmem hm score sc.Mvarpi →
      ENNReal.ofReal (1 - sc.theta) *
          ∫⁻ p, (execCalls score sc.Mvarpi (klCP T data sched score) (rr p.1) p.2 (nMax (T.S data sched)) : ℝ≥0∞) ∂μ +
        ENNReal.ofReal sc.theta *
          expectedCount (klAuxSampler T data sched score Csim Caux sc : Measure (Pt (T.S data sched) × ℕ)) ≤
      ENNReal.ofReal (klExpectedBound T data sched Csim Caux sc) := by
  intro sc
  have hmain := thm_kl_v3 T data sched prior hmem hm score εsc hεsc hass hdim epsbar hεle hsmall Csim Caux hCsim hCaux
  obtain ⟨-, -, hexp, -⟩ := hmain
  have hS := auxStatement_v3 T data sched prior hmem hm score εsc epsbar hεsc hεle hass hdim hsmall Csim Caux hCsim hCaux
  have hC : (1 : ℝ) ≤ 8 * Csim := by linarith
  have hCaux0 : (0 : ℝ) ≤ Caux := by linarith
  have hKA := auxCountConst_nonneg hC hCaux0 sc.Cu_nonneg
  have hlam : sc.Lam + sc.L0 ^ 4 ≤ (T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) *
      sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4) :=
    Lam_add_le sched.common (kexp T.toEarlyChoiceV3 data sched)
  have hL4 : 0 ≤ sc.L0 ^ 4 := pow_nonneg (by linarith [sc.one_le_L0]) _
  have hLam1 := sc.one_le_Lam
  have hd0 : 0 ≤ sc.dstar := sc.dstar_pos.le
  have hmax4 : (4 : ℝ) ≤ max 4 (auxCountConst (8 * Csim) Caux sc.Cu) := le_max_left _ _
  have hmaxK : auxCountConst (8 * Csim) Caux sc.Cu ≤ max 4 (auxCountConst (8 * Csim) Caux sc.Cu) := le_max_right _ _
  have hmax0 : 0 ≤ max 4 (auxCountConst (8 * Csim) Caux sc.Cu) := by linarith
  have hX : klCountBound T data sched Csim Caux sc =
      max 4 (auxCountConst (8 * Csim) Caux sc.Cu) * sc.dstar *
        ((T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) *
          sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4)) := by
    unfold klCountBound
    show _ = _ * data.dstar * _
    ring
  have hXge : sc.Lam + sc.L0 ^ 4 ≤ (T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) *
      sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4) := hlam
  refine ⟨?_, ?_, ?_⟩
  · -- adaptive branch: at most the cap, at most `W`
    have hMW : (sc.Mvarpi : ℝ) ≤ klCountBound T data sched Csim Caux sc := by
      have h1 := sc.Mvarpi_le_W
      have h2 := sc.W_le
      have hCW : sc.CW = 4 := rfl
      rw [hCW] at h2
      rw [hX]
      have h3 : 4 * sc.dstar * sc.Lam ≤ max 4 (auxCountConst (8 * Csim) Caux sc.Cu) * sc.dstar *
          (sc.Lam + sc.L0 ^ 4) := by
        have := mul_le_mul_of_nonneg_right hmax4 (mul_nonneg hd0 (by linarith : 0 ≤ sc.Lam))
        nlinarith [mul_nonneg (mul_nonneg hmax0 hd0) hL4]
      have h4 := mul_le_mul_of_nonneg_left hXge (mul_nonneg hmax0 hd0)
      linarith
    filter_upwards [ae_execCalls_le_reservedCount T data sched prior hmem hm score sc.Mvarpi] with x hx ω
    obtain ⟨h1, h2⟩ := hx ω
    have h3 : (execCalls score sc.Mvarpi (klCP T data sched score) (rr x) ω (nMax (T.S data sched)) : ℝ) ≤
        sc.Mvarpi := by exact_mod_cast h1.trans h2
    exact h3.trans hMW
  · -- auxiliary branch
    have hε0 := sc.epsH_pos
    have hε1 : sc.epsH < 1 := by linarith [sc.epsH_le]
    have hNaux : auxCountBound (8 * Csim) (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu sc.epsH)) sc.Lu sc.epsH ≤
        auxCountConst (8 * Csim) Caux sc.Cu * sc.dstar * sc.L0 ^ 4 :=
      auxCount_le hC hCaux0 sc.Cu_nonneg (by norm_num : (0 : ℝ) ≤ 2) sc.one_le_dstar sc.one_le_L0
        sc.log_dstar_le sc.Lu_nonneg sc.Lu_le hε0 hε1 sc.neg_log_epsH_le
    refine (hS.count.mono hNaux).mono ?_
    rw [hX]
    have h1 := mul_le_mul_of_nonneg_right hmaxK (mul_nonneg hd0 hL4)
    have h2 : max 4 (auxCountConst (8 * Csim) Caux sc.Cu) * sc.dstar * sc.L0 ^ 4 ≤
        max 4 (auxCountConst (8 * Csim) Caux sc.Cu) * sc.dstar *
          ((T.c.CL1 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched) + 1) *
            sched.common.L0 ^ (T.c.CL2 * kexp T.toEarlyChoiceV3 data sched + 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hmax0 hd0)
    nlinarith
  · -- expected count
    intro μ hμ
    have hrun := expectedCount_probabilityMixture
      (capRun T.toEarlyChoiceV3A data sched prior hmem hm score sc.Mvarpi : Measure (Pt (T.S data sched) × ℕ))
      (klAuxSampler T data sched score Csim Caux sc : Measure (Pt (T.S data sched) × ℕ)) sc.theta
    have hle := lintegral_execCalls_le T data sched prior hmem hm score sc.Mvarpi μ hμ
    calc _ ≤ ENNReal.ofReal (1 - sc.theta) *
            expectedCount (capRunLaw T.toEarlyChoiceV3A data sched prior hmem hm score sc.Mvarpi) +
          ENNReal.ofReal sc.theta * expectedCount
            (klAuxSampler T data sched score Csim Caux sc : Measure (Pt (T.S data sched) × ℕ)) :=
          add_le_add (mul_le_mul' le_rfl hle) le_rfl
      _ = expectedCount (klRunLaw T data sched prior hmem hm score Csim Caux sc) := hrun.symm
      _ ≤ _ := hexp


end Final

end SqrtDiffusion.Algorithm.V3KL
