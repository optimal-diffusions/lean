import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertClean

/-!
# `prop:first-exception` for the approximate-score coarse step: the exception of the manuscript and its deterministic consequences

`docs/implementation/T5-v3-firstexc.md`.  Manuscript: `global_accuracy.tex`, *Exceptional histories* (l. 100-143), `predictor_approximate_scores.tex`, *Exceptional events* before
`prop:predictor-certificate` (l. 99-103) and the proof of `prop:predictor-certificate`.

*For approximate scores, the first exception is the first failure of a starting posterior moment bound, a randomization bound, or a prescribed score error bound.*  The Lean event
`dirKLMsException` has exactly these components, as events of the history `q = (z, f)` (starting point, seed) of the coarse step:

* `dirKLMsStartFail`: the failure of the starting posterior moment bound `PosteriorExpMoment prior s z (1/32) (16 𝔡₁)` (exceptional event of localization);
* `dirKLMsScoreException`: a slot reached with no earlier exception, with the anchor accuracy and the localization (without the forward KL part at the last Euler slot), whose prescribed
  score error bounds fail (`eq:prescribed-score-error`: cache `E_c`, probes `c_cov √a L_h`, node and validation estimates, median score error of the forward KL statistic);
* `dirKLMsRandomization`: the exceptional events of randomization: the false decisions of the tests (the concentration events of `lem:approximate-moment-test`, the Markov events
  of the Gaussian filtering estimates, the completed median event of `lem:forward-kl-test`), the false rejections of the second moment tests and of the forward KL test (the same
  events on the completeness side), and the failure of the density comparison of `lem:gaussian-query` (`dirKLPredRetAll`).

It does *not* contain a localization failure at a later nominal point, in particular not `dirKLKLLocFull` at the last Euler slot, whose conclusion is the slot's own: those are
derived deterministically (`dirKLMs_good_of_accepted`, `dirKLMs_good_of_completeness`) from the starting localization, the accuracy events above, and either the acceptance of the
step (item (i)) or the comparison hypotheses (item (iii)).

* `dirKLGood_notGood_subset_of_conclusion`: generic first-exception decomposition of the complement of `dirKLAsmGood` with the last Euler slot's conclusion as a hypothesis (no `Acc`);
* `dirKLMs_good_of_accepted`: outside `dirKLMsException`, an accepted step is before the first exception of `dirKLPredGood` (item (i));
* `DirKLExactCompMult.eulerA`: the computed second moment bound at an Euler slot from the exact comparison data and the cache accuracy;
* `dirKLMs_good_of_completeness`: outside `dirKLMsException` and under the comparison hypotheses of (iii), every history is in `dirKLPredGood`;
* `dirKLMs_good_of_accepted` (item (i)), `dirKLMs_good_of_completeness` (item (iii)) and the capstone `predictor_certificate_approx_firstExc`: items (i) and (iii) outside `dirKLMsException`.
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

/-! ### Generic decomposition without acceptance -/

section Generic

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

variable {prior P hJ hNv s h score k kn kv Ec kl}

/-- **First-exception decomposition without acceptance.**  A history that is not before the first exception lies in the failure of the starting localization, the delivered false
decisions, or the score failures with the localization without the forward KL part, provided the conclusion of the second moment test at the last Euler slot holds whenever the
history is retained there (in the application: the computed second moment bound at the last Euler slot, derived from the exact comparison). -/
theorem dirKLGood_notGood_subset_of_conclusion
    (I : DirKLGoodIncl prior P hJ hNv s h score k kn kv Ec kl) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hq : q ∉ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hconc : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)) →
      q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J))) :
    q ∈ (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ∪ dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl ∪
        dirKLGoodScoreBucket prior P hJ hNv s h score k kn kv Ec kl := by
  obtain ⟨σ, hret, hc⟩ := asm_not_good (fun u t hut => dirApproxV3KLReach_mono u t hut) hq
  by_cases hside : q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ
  · have hbad : q ∈ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ := hc.resolve_left (fun h' => h' hside)
    have hflag := dirKLAsmFlag_subset σ ⟨hside, hbad⟩
    refine Or.inl (Or.inr ?_)
    rcases hflag with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨σ, hret.1, h1⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hret.1, h2⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hret.1, h3⟩))
    · exact Or.inr h4
  · have hLA : q ∈ (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ∨
        (q ∈ dirKLGoodLoc prior P hJ s h score k kl σ ∧
          q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ) := by
      cases σ with
      | cache => exact Or.inr ⟨mem_univ _, mem_univ _⟩
      | startCov =>
        by_cases hl : q ∈ dirKLAsmLoc prior P hJ s h score k kl .startCov
        · exact Or.inr ⟨hl, I.startAnc q hret⟩
        · exact Or.inl hl
      | eulerCov l => exact Or.inr (I.euler l q hret)
      | node kk i j => exact Or.inr ⟨mem_univ _, I.node kk i j q hret⟩
      | auxCov kk pt => exact Or.inr (I.aux kk pt q hret)
      | validation i j => exact Or.inr ⟨mem_univ _, I.val i j q hret⟩
    rcases hLA with hstart | ⟨hl, ha⟩
    · exact Or.inl (Or.inl hstart)
    by_cases hs : q ∈ dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ
    · exfalso
      cases σ with
      | cache => exact hside ⟨⟨hl, ha⟩, hs⟩
      | startCov => exact hside ⟨⟨hl, ha⟩, hs⟩
      | node kk i j => exact hside ⟨⟨hl, ha⟩, hs⟩
      | auxCov kk pt => exact hside ⟨⟨hl, ha⟩, hs⟩
      | validation i j => exact hside ⟨⟨hl, ha⟩, hs⟩
      | eulerCov l =>
        by_cases hlast : l = Fin.last P.J
        · subst hlast
          exact hside ⟨⟨⟨hl, fun _ => I.last q hret (hconc hret)⟩, ha⟩, hs⟩
        · exact hside ⟨⟨⟨hl, fun h' => absurd h' hlast⟩, ha⟩, hs⟩
    · exact Or.inr (mem_iUnion.mpr ⟨σ, ⟨⟨hret, hl⟩, ha⟩, hs⟩)

end Generic

/-! ### The exact-score comparison at an Euler slot -/

section EulerA

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {kl : DirKLKLParams} {Ec c0' : ℝ}
  {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}

/-- **The computed second moment bound at an Euler slot from the exact-score comparison data and the cache accuracy** (the Euler case of `dirKL_comp_of_exact_mult`, without any
reference to the first exception): `|A|_F ≤ κ L/20` at the computed Euler point `(u, x)`, and hence the conclusion `≤ 11 κ L` of the second moment test at the slot. -/
theorem DirKLExactCompMult.eulerA (X : DirKLExactCompMult prior P hJ s h score kl Ec c0' q) (l : Fin (P.J + 1))
    (hh : 0 < h) (hEc0 : 0 ≤ Ec) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec) :
    Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ P.κmom * P.L / 20 := by
  have hKr : forwardMomentsConst kl.κ * kl.K0 ≤ X.K := by
    refine le_trans ?_ X.hK
    have hC := (forwardMomentsConst_pos kl.κ).le
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg X.r]) hC
  have hθ := Tests.approxKLTheta_mem P.J (l.succ : ℕ)
  have := compTransfer_hAE_family_mult prior hκ hK0 X.hmS hh.le h3 X.hBx X.hstartX X.hlookX X.hKLX X.hs1 hEc0 hcache X.hc
    hKr X.hnumE hθ.1 hθ.2
  exact this.trans X.mE

/-- The conclusion of the second moment test at an Euler slot from the exact-score comparison data. -/
theorem DirKLExactCompMult.eulerConclusion (X : DirKLExactCompMult prior P hJ s h score kl Ec c0' q) (l : Fin (P.J + 1))
    (hh : 0 < h) (hEc0 : 0 ≤ Ec) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec) :
    q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov l) := by
  have hA := X.eulerA prior l hh hEc0 hκ hK0 h3 hcache
  have hmS := X.mS
  have hpos : 0 ≤ P.κmom * P.L := by
    have := X.hBx
    have h4 : 0 < X.Bx := this
    linarith
  show Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
    (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ 11 * (P.κmom * P.L)
  linarith

end EulerA

/-! ### The first exception of the manuscript -/

section Events

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **Exceptional event of localization**: the starting posterior moment bound `PosteriorExpMoment prior s z (1/32) (16 𝔡₁)` fails at the starting point `z`.  (Later real posterior
moment bounds follow deterministically: `lem:forward-posterior-moments`, `dirKLMs_good_of_accepted`, `dirKLMs_good_of_completeness`.) -/
def dirKLMsStartFail : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  (dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (klSched S h) .startCov)ᶜ

/-- **Exceptional events of the prescribed score error bounds** (`eq:prescribed-score-error`): a slot is reached with no earlier exception, its anchor accuracy and localization
(without the forward KL part at the last Euler slot) hold, and its prescribed score error bounds fail (cache `E_c`, probes `c_cov √a L_h`, node and validation estimates, the median
score error of the forward KL statistic). -/
def dirKLMsScoreException : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLGoodScoreBucket prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
    (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)

/-- **Randomization: false decisions.**  A test accepts although its conclusion fails, under the side conditions of the slot: the concentration events of
`lem:approximate-moment-test` at the starting, Euler and auxiliary slots, the Markov events of the node and validation estimates, and the completed median event of
`lem:forward-kl-test`. -/
def dirKLMsFalseDecision : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLGoodDeliv prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
    (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)

/-- **Randomization: false rejections** (the concentration events on the completeness side): a second moment test rejects at a reached slot although its side conditions and its
comparison hypothesis hold, or the forward KL test rejects although the forward KL at the computed Euler point is at most `c₀' = 1/(8 𝔏₂)`, under the side condition. -/
def dirKLMsFalseRejection : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  (⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ) ∪
    dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2))

/-- **Randomization: the density comparison of `lem:gaussian-query`** fails (`dirKLPredRetAll`: the forward KL retention at the good starting points and the Gaussian retention
clauses of the own draws of every evaluation). -/
def dirKLMsDensity : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  (dirKLPredRetAll S h prior score s)ᶜ

/-- **The exceptional events of randomization.** -/
def dirKLMsRandomization : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLMsFalseDecision S h prior score s ∪ dirKLMsFalseRejection S h prior score s ∪ dirKLMsDensity S h prior score s

/-- **The first exception of the approximate-score coarse step** (`global_accuracy.tex`, *Exceptional histories*): the failure of the starting posterior moment bound, of a
randomization bound, or of a prescribed score error bound. -/
def dirKLMsException : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLMsStartFail S h prior score s ∪ dirKLMsScoreException S h prior score s ∪ dirKLMsRandomization S h prior score s

variable {S h prior score s}

theorem dirKLMs_start_of_not {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hq : q ∉ dirKLMsException S h prior score s) : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) := by
  by_contra hc
  exact hq (Or.inl (Or.inl hc))

/-- Acceptance of the coarse step: every decision of the program is `true`. -/
theorem dirKLMs_acc_of_accepted {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι}
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true) (hF : 0 < S.prec h) :
    q ∈ dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score := by
  have hacc' := (dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) hF).1 hacc
  exact fun σ => hacc'.1 σ

end Events

/-! ### Item (i) and item (iii) outside the first exception -/

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hlo hhi

/-- **Outside the first exception, an accepted step is before the first exception of `dirKLPredGood`** (item (i)): the localization at the later nominal points, in particular
the forward KL localization at the last Euler slot, is derived from the starting localization, the acceptance of the step and the accuracy events. -/
theorem dirKLMs_good_of_accepted (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLMsException S h prior score s)
    (hacc : q ∈ dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score) :
    q ∈ dirKLPredGood S h prior score s := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  by_contra hng
  have hsub := (incl_sched G hlo hhi h0 h1 prior s score).compl_subset ⟨hng, hacc⟩
  simp only [dirKLMsException, dirKLMsStartFail, dirKLMsScoreException, dirKLMsRandomization, dirKLMsFalseDecision,
    mem_union, not_or] at hq
  rcases hsub with (h2 | h2) | h2
  · exact hq.1.1 h2
  · exact hq.2.1.1 h2
  · exact hq.1.2 h2

/-- **On accepted histories the first exception of the manuscript contains the Lean event `dirKLPredFirstException`**: `FE ∩ Acc ⊆ dirKLMsException`.  (The two events differ only on
histories that do not accept, where `dirKLPredFirstException` contains the failure of the localization at the last Euler slot of a step that legitimately rejects.) -/
theorem dirKLPredFirstException_inter_acc_subset :
    dirKLPredFirstException S h prior score s ∩ dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score ⊆
      dirKLMsException S h prior score s := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  rintro q ⟨hq, hacc⟩
  simp only [dirKLPredFirstException, mem_union] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · have hng : q ∉ dirKLPredGood S h prior score s := by
      rw [← mem_compl_iff, dirKLPredGood_compl_eq]; exact hq
    have hsub := (incl_sched G hlo hhi h0 h1 prior s score).compl_subset ⟨hng, hacc⟩
    rcases hsub with (h2 | h2) | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inr (Or.inl (Or.inl h2))
    · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inl (Or.inr (Or.inl hq)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr hq)))
  · exact Or.inr (Or.inr hq)

/-- **Outside the first exception and under the comparison hypotheses of (iii), every history is before the first exception of `dirKLPredGood`.**  The comparison hypotheses are those
of `prop:predictor-certificate` (iii): the starting covariance, the forward KL to the Euler look-ahead posterior, and the second moments at the Euler look-ahead point and at every
exact auxiliary point.  The localization at the last Euler slot (`dirKLKLLocFull`, which contains the conclusion of the slot's own test) is derived from the computed second moment
bound at the last Euler slot, which follows from the exact comparison and the cache accuracy of the retained history. -/
theorem dirKLMs_good_of_completeness
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLMsException S h prior score s)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000) :
    q ∈ dirKLPredGood S h prior score s := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) := dirKLMs_start_of_not hq
  have hL2 := S.L2_pos
  have hBx0 : 1 / S.L2 ^ 3 ≤ S.X.κ * S.tol h / 8000 := by
    have h1' := kappa_tol_ge G hlo hhi
    have h2 : 1 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := L2_huge S
      nlinarith [pow_pos hL2 2]
    linarith
  have hε0 : 0 ≤ S.X.κ / (8000 * S.L2) := by have := S.X.κ_pos; positivity
  have hε1 : S.X.κ / (8000 * S.L2) ≤ 1 / (100 * S.L2) := by
    have := S.X.κ_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have X := exactCompSched G hlo hhi prior s score q hBx0 le_rfl hε0 hε1 (r := 1 / 4)
    (by have := S.sched.common.one_lt_d1; nlinarith) hmS hstartX hlookX hKLX hauxX
    (fun kk pp => dirKLPred_exactAux_dist G hlo hhi prior s q.1 hmS hstartX hlookX hKLX hauxX kk pp)
  by_contra hng
  have hconc : q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) →
      q ∈ dirKLConclSet prior (schedParams S h) (schedParams_two_le_J S h) s h score (S.Ec h)
        (.eulerCov (Fin.last (schedParams S h).J)) := by
    intro hret
    have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler (Fin.last (schedParams S h).J))
    exact X.eulerConclusion prior (Fin.last _) hh Gd.hEc0 Gd.hkl.hκ Gd.hkl.hK0 Gd.hkl.h3κ hcache
  have hsub := dirKLGood_notGood_subset_of_conclusion (incl_sched G hlo hhi h0 h1 prior s score) hng hconc
  simp only [dirKLMsException, dirKLMsStartFail, dirKLMsScoreException, dirKLMsRandomization, dirKLMsFalseDecision,
    mem_union, not_or] at hq
  rcases hsub with (h2 | h2) | h2
  · exact hq.1.1 h2
  · exact hq.2.1.1 h2
  · exact hq.1.2 h2

end Main

end SqrtDiffusion.Algorithm.DirectApprox
