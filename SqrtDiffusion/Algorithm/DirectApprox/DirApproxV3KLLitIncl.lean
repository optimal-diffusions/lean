import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitDef
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseMs
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLVirtualReject

/-!
# The literal predictor exception: deterministic implication to the certificate consumers (slice C, part 2)

`docs/upper/full-coverage-20261020/LITERAL-EVENT-SIGNATURES.md`, slice C (E2).  Manuscript: `top_down_proof.tex`, lines 1060-1085.

* `dirKLMsException_subset_lit`: every history of the exception `dirKLMsException` of `DirApproxV3KLFirstExcDef` lies in the literal exception
  `dirKLLitException` (`DirApproxV3KLLitDef`) as soon as `c_rep ≤ dirKLRepConst`.  A violated prescribed bound of a reached evaluation is a raw failure at the
  uniform threshold `θ = c_cov √a_h L_h` (the class thresholds, the cache threshold `E_c` included, are at least `θ`), and a violated median score error is an
  individual replica error above `c_rep/𝔏₂` (the median is 1-Lipschitz in the sup norm).  The converse inclusion is false in general and is not claimed.
* `not_mem_dirKLMsException_of_not_lit`: the form used by the consumers whose hypothesis is `q ∉ dirKLMsException`.
* `predictor_certificate_approx_literal`: items (i) and (iii) of `prop:predictor-certificate` outside the literal exception.  Item (ii) is the
  probability bound of the literal exception and is not a consequence of the inclusion (slice E).
* `lastCoarse_acceptance_approx_lit`, `lastCoarse_no_fine_children_lit`, `rejection_of_virtual_certs_literal`: the consumers
  `lem:last-coarse-acceptance` and `lem:rejection` outside the literal exception.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

/-! ### The inclusion -/

section Inclusion

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

include G hlo hhi

/-- **The prescribed score error exception lies in the literal raw and replica failures.**  A slot reached with no earlier exception, whose score condition fails, has either a reached
evaluation whose raw error exceeds its class threshold (hence the uniform threshold `θ = c_cov √a_h L_h`, as every class threshold is at least `θ`, the cache threshold `E_c` included), or,
at the last Euler slot, a median score error above `η = dirKLRepConst/𝔏₂`, hence an individual replica error above `c_rep/𝔏₂` for `c_rep ≤ dirKLRepConst`. -/
theorem dirKLMsScoreException_subset_lit {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    dirKLMsScoreException S h prior score s ⊆
      dirKLLitRawFail S h prior score s ∪ dirKLLitReplicaFail S h prior score s c_rep := by
  intro q hq
  have ha : 0 < S.prec h := S.prec_pos h
  have Gd := dirKLPred_guards G hlo hhi
  have hsub := dirKLGood_scoreFailure_subset_last prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
    (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h) ha Set.univ
  have hq' : q ∈ (⋃ σ, dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h)
      (schedParams_Nval_pos S h) s h score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
      (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h) σ ∩
        dirKLGoodLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
          (klSched S h) σ ∩
        dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ ∩
        (dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
          (S.Ec h) (klSched S h) σ)ᶜ) ∩ Set.univ := ⟨hq, mem_univ _⟩
  rcases hsub hq' with hraw | hmed
  · left
    obtain ⟨e, he, hlt⟩ := mem_iUnion.mp hraw
    have hthr : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ dirApproxV3KLEvalThreshold (schedParams S h)
        (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
          (knSched S h (dirKLPredTheta / 90)) (S.Ec h)) e :=
      dirApproxV3KLEvalThreshold_ge (schedParams S h)
        (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
          (knSched S h (dirKLPredTheta / 90)) (S.Ec h))
        (θmin := S.X.cCov * Real.sqrt (S.prec h) * S.tol h) Gd.hEc le_rfl le_rfl le_rfl e
    rw [dirKLLitRawFail_eq_iUnion ha]
    exact mem_iUnion.mpr ⟨e, he.1.1.1.1, lt_of_le_of_lt hthr hlt⟩
  · right
    have hJc : 0 < (schedParams S h).Jcov := by
      have := schedParams_two_le_J S h
      show 0 < S.J
      exact lt_of_lt_of_le (by norm_num) this
    have hreach : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score
        (.eulerCov (Fin.last (schedParams S h).J)) := hmed.2.1
    have hη : (klSched S h).η = dirKLRepConst / S.L2 := rfl
    have hmf : dirKLRepConst / S.L2 < |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s
        (Real.exp (3 * h)) (S.prec h) S.J S.J q.1 (dirApproxV3Cache score s q.1)
        (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) (S.prec h) S.J S.J q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| := by
      have := hmed.1.1
      rw [hη] at this
      exact this
    have hJc' : 0 < S.J := hJc
    have hset := Tests.klStatisticError_subset (H := EuclideanSpace ℝ ι) prior (Oracle.normalizedField score) s
      (Real.exp (3 * h)) (S.prec h) dirKLRepConst S.L2 S.J S.J hJc' (fun z => z)
      (fun z => dirApproxV3Cache score s z)
    have hrep : ∃ i : Fin S.J, dirKLRepConst / S.L2 <
        |Tests.klReplicaErrorAt prior (Oracle.normalizedField score) s (Real.exp (3 * h)) (S.prec h) S.J S.J
          (fun z => z) (fun z => dirApproxV3Cache score s z) i
          (q.1, (dirApproxV3KLToSeeds q.2).gauss)| :=
      @hset (q.1, (dirApproxV3KLToSeeds q.2).gauss) hmf
    obtain ⟨i, hi⟩ := hrep
    rw [dirKLLitReplicaFail_eq_addr]
    refine ⟨hreach, i, lt_of_le_of_lt ?_ hi⟩
    have := S.L2_pos
    gcongr

/-- **WP-E2: every history of the exception `dirKLMsException` lies in the literal exception** (starting failure, randomization, raw failure of a reached evaluation at the uniform
threshold `c_cov √a_h L_h`, individual replica failure at `c_rep/𝔏₂`), for `c_rep ≤ dirKLRepConst`. -/
theorem dirKLMsException_subset_lit {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    dirKLMsException S h prior score s ⊆ dirKLLitException S h prior score s c_rep := by
  intro q hq
  rcases hq with (h1 | h1) | h1
  · exact (mem_dirKLLitException_iff c_rep q).2 (Or.inl h1)
  · rcases dirKLMsScoreException_subset_lit G hlo hhi prior score s hc h1 with h2 | h2
    · exact (mem_dirKLLitException_iff c_rep q).2 (Or.inr (Or.inr (Or.inl h2)))
    · exact (mem_dirKLLitException_iff c_rep q).2 (Or.inr (Or.inr (Or.inr h2)))
  · exact (mem_dirKLLitException_iff c_rep q).2 (Or.inr (Or.inl h1))

/-- **The form used by the consumers**: outside the literal exception means outside `dirKLMsException`. -/
theorem not_mem_dirKLMsException_of_not_lit {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hq : q ∉ dirKLLitException S h prior score s c_rep) : q ∉ dirKLMsException S h prior score s :=
  fun h' => hq (dirKLMsException_subset_lit G hlo hhi prior score s hc h')

end Inclusion

/-! ### Replica failure and the median -/

section Median

variable {S : DirApproxSchedData} {h : ℝ}
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : ℝ}

/-- **No replica failure at tolerance `c_rep/𝔏₂` implies the median bound** (one-way: the converse is false, `exists_replica_error_without_median_error`): at a history that executed
the arrays (the last Euler slot is reached), if no individual replica is off by more than `c_rep/𝔏₂`, `c_rep ≤ dirKLRepConst`, then the median score error is at most `η = dirKLRepConst/𝔏₂`. -/
theorem dirKLLit_median_le_of_not_replicaFail {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hn : q ∉ dirKLLitReplicaFail S h prior score s c_rep)
    (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score
      (.eulerCov (Fin.last (schedParams S h).J))) :
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) (schedParams S h).a
        (schedParams S h).J (schedParams S h).Jcov q.1 (dirApproxV3Cache score s q.1)
        (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) (schedParams S h).a (schedParams S h).J
        (schedParams S h).Jcov q.1 (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤
      (klSched S h).η := by
  rw [dirKLLitReplicaFail_eq_addr] at hn
  exact dirKLLit_median_le_of_not_replicaAddr hc hn hr

end Median

/-! ### Item (i) and item (iii) of `prop:predictor-certificate` outside the literal exception -/

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
include G hlo hhi

/-- **The starting posterior moment bound outside the literal exception** (`P1`). -/
theorem dirKLLit_start_of_not {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    {q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)}
    (hq : q ∉ dirKLLitException S h prior score s c_rep) :
    PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
  dirKLMs_start_of_not (not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq)

/-- **Outside the literal exception an accepted step is before the first exception of `dirKLPredGood`** (item (i)). -/
theorem dirKLLit_good_of_accepted {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLLitException S h prior score s c_rep)
    (hacc : q ∈ dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score) :
    q ∈ dirKLPredGood S h prior score s :=
  dirKLMs_good_of_accepted G hlo hhi prior score s q
    (not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq) hacc

/-- **Outside the literal exception and under the comparison hypotheses of (iii), every history is before the first exception of `dirKLPredGood`.** -/
theorem dirKLLit_good_of_completeness {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLLitException S h prior score s c_rep)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000) :
    q ∈ dirKLPredGood S h prior score s :=
  dirKLMs_good_of_completeness G hlo hhi prior score s q
    (not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq) hstartX hlookX hKLX hauxX

end Main

section Capstone

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hF hhi hprior hscore hass hu

/-- **`prop:predictor-certificate` outside the literal exception, items (i) and (iii)** (coarse local step on `[s, s + h]`, `h_f < h ≤ h_c`, the parameters of `eq:schedule`), for every `c_rep ≤ dirKLRepConst`.
The conclusions and the comparison hypotheses are those of `predictor_certificate_approx_firstExc`; the schedule hypotheses `κ ≤ 1/64`, `κ_mix ≤ 1`, `κ_mix ≥ 1/4 + 4/𝔏₁` of that theorem
are used only for its item (ii), the probability bound, and are not needed here.  Item (ii) for the literal exception is a probability statement and is proved separately.

* **(i)** For every history outside `dirKLLitException`, an accepted candidate satisfies the conclusions of `predictor_certificate_approx` (i).
* **(iii)** For every history outside `dirKLLitException` whose exact-score comparison satisfies the hypotheses of `predictor_certificate_approx` (iii), the coarse step accepts. -/
theorem predictor_certificate_approx_literal {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    -- (i)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLLitException S h prior score s c_rep →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true →
      ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
      (∀ u ∈ Icc s (s + h),
        PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K u) (dirKLPredTheta / 90)
          (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) ∧
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h)
          (schedParams_two_le_J S h) s h score q.1 (dirApproxV3KLToSeeds q.2) (schedParams S h).K u))) ≤
          632 * (12 * S.tol h)) ∧
      (∀ i : Fin (NN S + 1), ∀ t ∈ directCoarsePanel (NN S + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K) d (directCoarsePanel (NN S + 1) s h i) t →
        ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2) (schedParams S h).K t)‖ ≤ S.eps h)) ∧
    -- (iii)
    (∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLLitException S h prior score s c_rep →
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000 →
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000 →
      Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2) →
      (∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
        Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
          (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000) →
      ∀ {r' : ℝ}, r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) →
      (∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
        ∀ d : EuclideanSpace ℝ (Fin S.data.d),
        HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
          (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
          (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
        ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (directCoarsePicard (schedParams_two_le_J S h) s h q.1
          (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
          (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r') →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true) := by
  have hlo : S.hF ≤ h := hF.le
  refine ⟨?_, ?_⟩
  · intro q hq hacc
    have hAcc := dirKLMs_acc_of_accepted hacc (S.prec_pos h)
    exact dirKLPred_certificates G hlo hhi prior hprior score hscore s umax εsc hass hu hF q
      (dirKLLit_good_of_accepted G hlo hhi prior score s hc q hq hAcc) hacc
  · intro q hq hstartX hlookX hKLX hauxX r' hr' hexact
    have hgood := dirKLLit_good_of_completeness G hlo hhi prior score s hc q hq hstartX hlookX hKLX hauxX
    have hq0 := not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq
    have hq' := hq0
    simp only [dirKLMsException, dirKLMsRandomization, dirKLMsFalseRejection, mem_union, not_or] at hq'
    exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hq'.2.1.2.1
      hq'.2.1.2.2 hstartX hlookX hKLX hauxX hr' hexact

end Capstone

/-! ### `lem:last-coarse-acceptance` and `lem:rejection` outside the literal exception -/

section LastCoarse

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable (GLc : DirKLSchedCalLast S)
variable {h : ℝ} (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G GLc hhi h2 hprior hscore hass hu

/-- **`lem:last-coarse-acceptance` (approximate scores, `h_f ≤ h ≤ min{h_c, 2 h_f}`) outside the literal exception.** -/
theorem lastCoarse_acceptance_approx_lit_of_le (hlo : S.hF ≤ h) {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLLitException S h prior score s c_rep →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  fun q hq => lastCoarse_acceptance_approx_ms_of_le G prior GLc hlo hhi h2 hprior score hscore s umax εsc hass hu q
    (not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq)

/-- **`lem:last-coarse-acceptance` (approximate scores) for `h_f < h ≤ min{h_c, 2 h_f}` outside the literal exception.** -/
theorem lastCoarse_acceptance_approx_lit (hF : S.hF < h) {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLLitException S h prior score s c_rep →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  lastCoarse_acceptance_approx_lit_of_le G prior GLc hhi h2 hprior score hscore s umax εsc hass hu hF.le hc

end LastCoarse

section NoFineChildren

open SqrtDiffusion.Algorithm

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score))
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)

include G GLc hprior hscore hass in
/-- **No adaptive fine children before the literal exception** (`lem:last-coarse-acceptance`, the vocabulary of `lastCoarse_no_fine_children_ms`): the geometry of the last dyadic depth, and
acceptance of every history outside `dirKLLitException` for `c_rep ≤ dirKLRepConst`. -/
theorem lastCoarse_no_fine_children_lit (g : ShiftedGrid) {m : ℕ} (hf : 0 < S.hF) (a : g.CoarseAddress S.hF m)
    (ha : a.2.1.val + 1 = g.fineDepth S.hF)
    (hC : (g.intervalView (g.coarseInclusion a)).length ≤ S.hC)
    (hu : (g.intervalView (g.coarseInclusion a)).left + 3 * (g.intervalView (g.coarseInclusion a)).length +
      Real.log (Oracle.queryScale (S.prec (g.intervalView (g.coarseInclusion a)).length)) ≤ umax)
    {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    S.hF < (g.intervalView (g.coarseInclusion a)).length ∧
    (g.intervalView (g.coarseInclusion a)).length ≤ 2 * S.hF ∧
    (g.intervalView (g.coarseLeft a)).length ≤ S.hF ∧ (g.intervalView (g.coarseRight a)).length ≤ S.hF ∧
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) ×
        DirApproxV3KLFlat (schedParams S (g.intervalView (g.coarseInclusion a)).length) (Fin S.data.d),
      q ∉ dirKLLitException S (g.intervalView (g.coarseInclusion a)).length prior score
        (g.intervalView (g.coarseInclusion a)).left c_rep →
      (dirApproxV3KLCoarsePotential (schedParams S (g.intervalView (g.coarseInclusion a)).length)
        (schedParams_two_le_J S _) (schedParams_Nval_pos S _) (g.intervalView (g.coarseInclusion a)).left
        (g.intervalView (g.coarseInclusion a)).length q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lastCoarse_no_fine_children_ms G GLc prior hprior score hscore umax εsc hass g hf a ha hC hu
  exact ⟨h1, h2, h3, h4, fun q hq => h5 q
    (not_mem_dirKLMsException_of_not_lit G h1.le hC prior score _ hc hq)⟩

end NoFineChildren

section Rejection

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hlo hhi hprior hscore hass hu

/-- **`lem:rejection` (Rejections are virtual failures) outside the literal exception**, for every coarse step size `h_f ≤ h ≤ h_c` and `c_rep ≤ dirKLRepConst`. -/
theorem rejection_of_virtual_certs_literal {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000)
    {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLLitException S h prior score s c_rep → VirtualCerts S h prior s q.1 cv →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  fun q hq V => rejection_of_virtual_certs G prior hlo hhi hprior score hscore s umax εsc hass hu hcv0 hcv q
    (not_mem_dirKLMsException_of_not_lit G hlo hhi prior score s hc hq) V

end Rejection

end SqrtDiffusion.Algorithm.DirectApprox
