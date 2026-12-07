import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertDom

/-!
# `prop:predictor-certificate` (ii) for approximate scores: the weighted first prescribed score exception

`docs/implementation/T5-v3-predcert.md`.  For every restricted measure `μ ≤ q_s` of starting points (a starting weight `w ∈ [0, 1]` against `q_s`), the weighted probability of a first prescribed score
exception is at most `ofReal(T₁) + ofReal(T₂)` with `T₁, T₂` the explicit `𝔏₂⁹ h̄ ε_sc²/η`-type terms of `dirKLAsm_firstScoreFailure`, on the retention event `dirKLPredRetAll` of the Gaussian
density comparison (`lem:gaussian-query`), whose complement has weighted probability at most `(J (J + 2) 2 + card Eval) μ(univ) e^{-𝔏₁/2}`.

* `dirKLPredBarX`, `dirKLPredRetKL`, `dirKLPredRetAll`: the exact-score Euler points of the quadrature nodes and the retention event;
* `dirKLPredFirstScoreException`: the first prescribed score exception (a retained slot whose localization and anchor accuracy hold and whose prescribed score error bounds fail);
* `dirKLPred_evalTime_le`: every query time is at most `s + 3h + log b`;
* `dirKLPred_firstScoreFailure`, `dirKLPred_retAll_compl_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Defs

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- The exact-score nominal points of the `J + 2` quadrature nodes of the forward KL test: `barX_j(z) = z + (v_j - 1) m_s(z)`. -/
def dirKLPredBarX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun j => Posterior.eulerMap prior s (Real.log (Tests.approxKLScale (Real.exp (3 * h)) S.J j))

/-- The retention of the forward KL arrays at the good starting points. -/
def dirKLPredRetKL : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  {q | q.1 ∈ dirKLPredStart S h prior score s →
    (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) (dirKLPredBarX S h prior s)}

/-- **The retention event of the density comparison** (`lem:gaussian-query`): the forward KL retention at the good starting points and the Gaussian retention clauses of the own draws of every
evaluation, with `L = 𝔏₁`, `c = 1` (the exceptional events of randomization of the density comparison are its complement). -/
def dirKLPredRetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLPredRetKL S h prior score s ∩
    dirKLRetOwnAll prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      (dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h S.A.cRho le_rfl)
      S.L1 1

/-- **The first prescribed score exception** of the coarse step: a slot is reached with no earlier exception, its localization and anchor accuracy hold, and its prescribed score error bounds
(`eq:prescribed-score-error`; the cache error `E_c`, the probes `c_cov √a L_h`, the node and validation estimates, the median score error of the forward KL statistic) fail.  Constants of the side
family `kSide S ϑ`, `knSched S h (ϑ/90)`, `klSched S h` with `ϑ = 1/10400`. -/
def dirKLPredFirstScoreException : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  ⋃ σ, dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ ∩
      dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (klSched S h) σ ∩
      dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ ∩
      (dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ)ᶜ

/-- **The bound of (ii)**: the two explicit terms of `dirKLAsm_firstScoreFailure` (`𝔏₂⁹ h̄ ε_sc²/η` for the prescribed bounds of the evaluations, `J_cov (288 C'(1 + B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η` for the
median score error of the forward KL statistic), with `C_dom = C_cand e²`, `L = 𝔏₁`, `c = 1`, `C_n = e`, `tr = a_h 16 d₁/c_f`, `B_δ = (b (e^{3h} - 1) E_c/√a_h)²`, `ϑ = c_rep` (`dirKLRepConst`). -/
def dirKLPredScoreBound (S : DirApproxSchedData) (h εsc : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 *
    S.sched.barH h * εsc ^ 2 / S.eta) +
  ENNReal.ofReal (((S.J : ℝ) * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * S.L1) +
    S.prec h * (16 * S.d1 / dirKLPredTheta) / 2)) *
    (1 + (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) *
    (S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta)

/-- **The failure bound of the density comparison** (`lem:gaussian-query`): `(J (J + 2) 2 + card Eval) μ(univ) e^{-𝔏₁/2}`. -/
def dirKLPredRandBound (S : DirApproxSchedData) (h : ℝ) {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  ((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-S.L1 / (2 * 1)))) +
      (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) *
        (μ univ * ENNReal.ofReal (Real.exp (-S.L1 / (2 * 1))))

end Defs

section Time

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (s : ℝ)
include hlo

/-- **Every query time of the coarse step is at most `s + 3h + log b`** (`b = √(1 + a_h)`): the nodes and validation nodes lie in `[s, s + h]`, the Euler points and the
auxiliary points in `[s, s + 3h]`, and the probes and estimates are evaluated at `u + log b`. -/
theorem dirKLPred_evalTime_le (e : DirApproxV3KLEval (schedParams S h)) :
    dirApproxV3KLEvalTime (schedParams S h).a
        (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e ≤
      s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) := by
  show _ ≤ s + 3 * h + Real.log (Oracle.queryScale (schedParams S h).a)
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hah : 0 < S.prec h := S.prec_pos h
  have hlogb : 0 ≤ Real.log (Oracle.queryScale (schedParams S h).a) :=
    Real.log_nonneg (by
      unfold Oracle.queryScale
      exact Real.one_le_sqrt.mpr (by have : 0 < (schedParams S h).a := hah; linarith))
  have hslot : ∀ σ : DirApproxV3KLSlot (schedParams S h),
      dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h σ ≤ s + 3 * h := by
    intro σ
    cases σ with
    | cache => show s ≤ s + 3 * h; linarith
    | startCov => show s ≤ s + 3 * h; linarith
    | eulerCov l =>
      show s + Real.log (dirApproxV3KLScale (schedParams S h) h l.succ) ≤ s + 3 * h
      have := (klNode_log_mem hh.le S.J l.succ).2
      change s + Real.log (Tests.approxKLScale (Real.exp (3 * h)) S.J l.succ) ≤ s + 3 * h
      linarith
    | node kk i j =>
      have := (dirApproxCoarseNode_mem' (schedParams S h) s h (schedParams_two_le_J S h) hh i j).2
      show coarseNode (schedParams_two_le_J S h) s h i j ≤ s + 3 * h
      linarith
    | auxCov kk p => exact le_rfl
    | validation i j =>
      have := (dirApproxValNode_mem (schedParams S h) (schedParams_Nval_pos S h) s h (schedParams_two_le_J S h) hh i j).2
      show dirApproxValNode (schedParams_Nval_pos S h) s h i j ≤ s + 3 * h
      linarith
  unfold dirApproxV3KLEvalTime
  split_ifs
  · linarith [hslot e.1]
  · linarith [hslot e.1]

end Time

section Helper

/-- A set of histories whose starting point lies in `A` has at most the mass for the restricted starting measure. -/
theorem prod_le_restrict_prod {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    [SFinite μ] [SFinite ν] (A : Set E) (X : Set (E × F)) (hXA : X ⊆ {q | q.1 ∈ A}) :
    (μ.prod ν) X ≤ ((μ.restrict A).prod ν) X := by
  have e1 : (μ.restrict A).prod ν = (μ.prod ν).restrict (A ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1]
  refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
  intro q hq
  exact ⟨hq, hXA hq, mem_univ _⟩

end Helper

section Prob

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)

include G hlo hhi

/-- The scalar hypotheses of the schedule guards, for the constants of this module. -/
theorem dirKLPred_guards :
    DirKLScheduleGuards S h dirKLPredTheta S.L1 1 (dirKLCandConst S * Real.exp 2) := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have hL : 0 < S.L1 := S.L1_pos
  have hLc1 : (1 : ℝ) / S.L1 ≤ 1 := by
    have := S.L1_ge
    rw [div_le_one hL]; linarith
  exact dirKL_schedule_guards G hlo hhi h0 h1 hL one_pos le_rfl hLc1 le_rfl

include hκ hκmix hprior hscore hmu

/-- **`prop:predictor-certificate` (ii), on the retention event.**  For every restricted measure `μ ≤ q_s` of starting points, the weighted first prescribed score exception on the
retention event `dirKLPredRetAll` has mass at most the explicit `𝔏₂⁹ h̄ ε_sc²/η`-terms below (`C_dom = C_cand e²`, `L = 𝔏₁`, `c = 1`, `C_n = e`, `tr = a_h 16 d₁/c_f`,
`B_δ = (b (e^{3h} - 1) E_c/√a_h)²`, `ϑ = 1/𝔏₁`). -/
theorem dirKLPred_firstScoreFailure
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLPredFirstScoreException S h prior score s ∩ dirKLPredRetAll S h prior score s) ≤
      dirKLPredScoreBound S h εsc := by
  have Gd := dirKLPred_guards G hlo hhi
  have hh0 : 0 ≤ h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hL : 0 < S.L1 := S.L1_pos
  have hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
      Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ 1 / S.L1 := by
    have hJ0 : 0 < S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0, ⟨0, by show 0 < 2 * S.J; omega⟩⟩ (by simp)
  have hyp := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s μ hmu Gd.Num Gd.hcfpos umax εsc hass hu hmarg
  have hdomW := dirKLPred_hdomW G hlo hhi hκ hκmix prior hprior score hscore s μ hmu (dirKLPredRetAll S h prior score s)
    (fun q hq e he => hq.2 e he)
  have hdom : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLAsmRetainedE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) (dirKLPredRetAll S h prior score s) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e) ≤
      ENNReal.ofReal (dirKLCandConst S * Real.exp 2) • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e) := by
    intro e
    refine le_trans ?_ (hdomW e)
    unfold Oracle.restrictedQueryLaw
    refine Measure.map_mono (Measure.restrict_mono ?_ le_rfl)
      (measurable_dirKLAsmEvalQuery (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score hscore e)
    intro q hq
    exact ⟨⟨⟨hq.1.1.1, dirKLAsmLoc_subset_good _ _ _ _ _ _ _ _ _ hq.1.1.2⟩, hq.1.2⟩, hq.2⟩
  have hCd0 : 0 ≤ dirKLCandConst S * Real.exp 2 := Gd.hCd1.trans' zero_le_one
  have hEcA := dirKLAsm_firstScoreFailure_A S hh0 h3 (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score
    hscore s (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
    (klSched S h) rfl rfl rfl Gd.hEc (dirKLPredStart S h prior score s)
    (fun q hq => dirKLPredStart_of_retained rfl Gd.Num (dirKLGood_start_lt_euler (Fin.last _)) hq)
    (dirKLPredRetAll S h prior score s) umax εsc hass
    (fun e => (dirKLPred_evalTime_le hlo s e).trans hu) hCd0 hdom S.L1 1 (Real.exp 1)
    (S.prec h * (16 * S.d1 / dirKLPredTheta))
    ((Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) dirKLRepConst hL one_pos
    (Real.exp_pos 1).le
    (by have := S.sched.common.one_lt_d1; have := S.prec_pos h; unfold dirKLPredTheta; positivity) (sq_nonneg _)
    dirKLRepConst_pos rfl (dirKLPredBarX S h prior s)
    (fun j => Posterior.measurable_eulerMap prior hp2 s _) hyp (fun q hq hqA => hq.1 hqA)
  exact hEcA

/-- **The density comparison retains with probability `1 - O(e^{-𝔏₁/2})`** (`lem:gaussian-query`): the weighted mass of the complement of `dirKLPredRetAll`. -/
theorem dirKLPred_retAll_compl_le
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLPredRetAll S h prior score s)ᶜ ≤
      dirKLPredRandBound S h μ := by
  have Gd := dirKLPred_guards G hlo hhi
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hL : 0 < S.L1 := S.L1_pos
  have hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
      Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ 1 / S.L1 := by
    have hJ0 : 0 < S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0, ⟨0, by show 0 < 2 * S.J; omega⟩⟩ (by simp)
  have hyp := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s μ hmu Gd.Num Gd.hcfpos umax εsc hass hu hmarg
  have hb : ∀ j, Measurable (dirKLPredBarX S h prior s j) := fun j => Posterior.measurable_eulerMap prior hp2 s _
  have hsub : (dirKLPredRetAll S h prior score s)ᶜ ⊆
      {q | q.1 ∈ dirKLPredStart S h prior score s ∧ q ∈ (dirKLGoodRetKL S h prior score s (dirKLPredBarX S h prior s))ᶜ} ∪
      (dirKLRetOwnAll prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h S.A.cRho le_rfl)
        S.L1 1)ᶜ := by
    intro q hq
    by_cases hr : q ∈ dirKLRetOwnAll prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h S.A.cRho le_rfl)
        S.L1 1
    · left
      have : q ∉ dirKLPredRetKL S h prior score s := fun hk => hq ⟨hk, hr⟩
      simp only [dirKLPredRetKL, Set.mem_ofPred_eq, not_imp] at this
      exact ⟨this.1, this.2⟩
    · right; exact hr
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · set X : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
      {q | q.1 ∈ dirKLPredStart S h prior score s ∧ q ∈ (dirKLGoodRetKL S h prior score s (dirKLPredBarX S h prior s))ᶜ}
      with hX
    have hXA : X ⊆ {q | q.1 ∈ dirKLPredStart S h prior score s} := fun q hq => hq.1
    have h1 := prod_le_restrict_prod μ (dirApproxV3KLSeedLaw (schedParams S h) ι) (dirKLPredStart S h prior score s) X hXA
    refine h1.trans ((measure_mono (fun q hq => hq.2)).trans ?_)
    refine (dirKLGood_retKL_compl_le S (μ.restrict (dirKLPredStart S h prior score s)) prior score hscore s S.L1 1 (Real.exp 1)
      (S.prec h * (16 * S.d1 / dirKLPredTheta))
      ((Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) εsc hL one_pos
      (dirKLPredBarX S h prior s) hb hyp).trans ?_
    gcongr
    exact Measure.restrict_le_self
  · exact dirKL_retOwnAll_compl_le prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      hscore μ _ (measurable_dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
        hp2 S.A.cRho le_rfl) S.L1 1 hL one_pos

end Prob

end SqrtDiffusion.Algorithm.DirectApprox
