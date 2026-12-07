import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertII

/-!
# `prop:predictor-certificate` for the approximate-score coarse step: events, certificates (i) and the zero-measure instance

`docs/implementation/T5-v3-predcert.md`.

* `dirKLPredGood`: the histories before the first exception (every reached slot satisfies its side conditions and is not a false decision);
  `dirKLPredFirstExceptionGood` and `dirKLPredGood_compl_eq`: its complement as the union, over the slots retained with no earlier exception, of the localization failure, the
  anchor accuracy failure, the prescribed score error failure and the false decision;
* `dirKLPredFirstException`: the first exception with all its components (these four, the false rejections of the second moment tests and of the forward KL test, and the failure of the
  density comparison `dirKLPredRetAll`);
* `dirKLPredInputs0`: the hypothesis structure `DirApproxV3KLAsmExpInputs` of the end-to-end assembly for the zero restricted measure (the per-history statements (i) and (iii) do not
  depend on the measure of starting points);
* `dirKLPred_certificates`: item (i).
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

section Events

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **Before the first exception** (`eq:predictor-bounds`' setting): every reached slot satisfies its side conditions (the localization at its nominal point, the anchor accuracy, the prescribed
score error bounds) and is not a false decision.  Constants of the side family `kSide S ϑ`, `knSched S h (ϑ/90)`, `klSched S h`, `ϑ = 1/10400`. -/
def dirKLPredGood : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
    (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)

/-- **The first exception of localization, of the prescribed score error bounds and of the false decisions**: the slots retained with no earlier exception at which the localization
fails, or it holds and the anchor accuracy fails, or both hold and the prescribed score error bounds fail, or the side conditions hold and the decision is false (the concentration
and Markov events of randomization). -/
def dirKLPredFirstExceptionGood : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  ⋃ σ, dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ ∩
    ((dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (klSched S h) σ)ᶜ ∪
      (dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (klSched S h) σ ∩
        (dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ)ᶜ) ∪
      (dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (klSched S h) σ ∩
        dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ ∩
        (dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) σ)ᶜ) ∪
      (dirKLAsmFlag prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ))

/-- **The complement of `dirKLPredGood` is the first exception of localization, of the prescribed score error bounds and of the false decisions** (the minimal-stage argument
`asm_not_good`). -/
theorem dirKLPredGood_compl_eq :
    (dirKLPredGood S h prior score s)ᶜ = dirKLPredFirstExceptionGood S h prior score s := by
  ext q
  constructor
  · intro hq
    obtain ⟨t, ht, hc⟩ := asm_not_good (reach := dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score)
      (side := dirKLAsmSide prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h))
      (bad := dirKLAsmBad prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h))
      (fun u t hut => dirApproxV3KLReach_mono u t hut) hq
    refine mem_iUnion.mpr ⟨t, ht, ?_⟩
    by_cases hside : q ∈ dirKLAsmSide prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) t
    · rcases hc with hc | hc
      · exact absurd hside hc
      · exact Or.inr ⟨hside, hc⟩
    · by_cases hl : q ∈ dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
          (klSched S h) t
      · by_cases ha : q ∈ dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
            (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) t
        · exact Or.inl (Or.inr ⟨⟨hl, ha⟩, fun hs => hside ⟨⟨hl, ha⟩, hs⟩⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hl, ha⟩))
      · exact Or.inl (Or.inl (Or.inl hl))
  · intro hq hgood
    obtain ⟨t, ht, hc⟩ := mem_iUnion.mp hq
    have hg := hgood t ht.1
    rcases hc with ((hc | hc) | hc) | hc
    · exact hc hg.1.1.1
    · exact hc.2 hg.1.1.2
    · exact hc.2 hg.1.2
    · exact hg.2 hc.2

end Events

section Inputs0

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hlo hhi hprior hscore hass hu

/-- The (ii)-inputs of the end-to-end assembly for the zero restricted measure of starting points (all domination and replica statements are vacuous). -/
def dirKLPredFail0 :
    DirApproxV3KLFailInputs S h prior (0 : Measure (EuclideanSpace ℝ (Fin S.data.d))) s score (kSide S dirKLPredTheta)
      (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (klSched S h) where
  RetAll := ∅
  umax := umax
  εsc := εsc
  hass := hass
  hu := fun e => (dirKLPred_evalTime_le hlo s e).trans hu
  Cd := 0
  hCd := le_rfl
  hdom := fun e => by simp [Oracle.restrictedQueryLaw]
  L := S.L1
  c := 1
  Cn := Real.exp 1
  traceBudget := S.prec h * (16 * S.d1 / dirKLPredTheta)
  Bδ := (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2
  ϑ := dirKLRepConst
  hL := S.L1_pos
  hc0 := one_pos
  hCn := (Real.exp_pos 1).le
  hT := by have := S.sched.common.one_lt_d1; have := S.prec_pos h; unfold dirKLPredTheta; positivity
  hB := sq_nonneg _
  hϑ := dirKLRepConst_pos
  hη := rfl
  barX := dirKLPredBarX S h prior s
  hb := fun j => Posterior.measurable_eulerMap prior (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) s _
  hyp := by
    have Gd := dirKLPred_guards G hlo hhi
    have hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
        Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ 1 / S.L1 := by
      have hJ0 : 0 < S.J := S.sched.common.J_pos
      exact Gd.hmargin ⟨.eulerCov 0, ⟨0, by show 0 < 2 * S.J; omega⟩⟩ (by simp)
    have := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s (0 : Measure (EuclideanSpace ℝ (Fin S.data.d)))
      (Measure.zero_le _) Gd.Num Gd.hcfpos umax εsc hass hu hmarg
    rwa [Measure.restrict_zero] at this
  hRet := by intro q hq; exact absurd hq (by simp)

/-- **The hypothesis structure of the end-to-end assembly** for the zero restricted measure of starting points: every scalar field is a theorem of the schedule
(`inputsSched`), the per-history statements (i) and (iii) do not involve the measure. -/
def dirKLPredInputs0 :
    DirApproxV3KLAsmExpInputs S h prior (0 : Measure (EuclideanSpace ℝ (Fin S.data.d))) s score (NN S) dirKLPredTheta :=
  inputsSched G hlo hhi (by unfold dirKLPredTheta; norm_num) (by unfold dirKLPredTheta; norm_num) prior 0 s score hscore (Measure.zero_le _)
    (dirKLPredFail0 G hlo hhi prior hprior score hscore s umax εsc hass hu)

/-- **`prop:predictor-certificate` (i): the accepted candidate before the first exception.**  For every history before the first exception (`dirKLPredGood`) that the coarse step accepts, the
stored candidate `Z^P = Z^{[K_Pic]}` satisfies, for every `u ∈ [s, s + h]`, the real posterior exponential moment bound `eq:exp-moment` with exponent `ϑ/90` and level
`1000 J³ 𝔡₁ 𝔏₂²` (`𝔏₁^C 𝔡₁`) and `|C_u(Z^P(u))|_F ≤ 7584 L_h` (`≲ L_h`), the cache error is at most `E_c`, and the residual bound `eq:predictor-bounds` `|d - m_t(Z^P(t))| ≤ ε_h` holds
for every one-sided derivative `d` of the candidate on every panel (coarse step sizes `h_f < h ≤ h_c`). -/
theorem dirKLPred_certificates (hF : S.hF < h) (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hgood : q ∈ dirKLPredGood S h prior score s)
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true) :
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
    (∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K u) (dirKLPredTheta / 90) (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h
        score q.1 (dirApproxV3KLToSeeds q.2) (schedParams S h).K u))) ≤ 632 * (12 * S.tol h)) ∧
    (∀ i : Fin (NN S + 1), ∀ t ∈ directCoarsePanel (NN S + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K) d (directCoarsePanel (NN S + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K t)‖ ≤ S.eps h) := by
  let A0 := dirKLPredInputs0 G hlo hhi prior hprior score hscore s umax εsc hass hu
  have hacc' := (dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) (S.prec_pos h)).1 hacc
  have hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score σ := fun σ => hacc'.1 σ
  have hc := dirKLAsm_certificates_sched_exp S prior 0 s score G.compBounds A0 hlo hhi q hgood hall
  refine ⟨hc.2.1, fun u hu' => ⟨(hc.2.2.1 u hu').1.mono_budget (Knode_le G hlo hhi), (hc.2.2.1 u hu').2⟩, ?_⟩
  exact dirKLAsm_residual_sched_exp S prior 0 s score A0 hF hhi G.compBounds G.compExtra q hgood hall hacc'.2

end Inputs0

end SqrtDiffusion.Algorithm.DirectApprox
