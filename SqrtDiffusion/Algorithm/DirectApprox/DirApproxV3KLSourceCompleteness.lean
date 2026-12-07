import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceEvents
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseMs
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLVirtualReject

/-! Completeness with the frozen source's actual reached primitive exceptions.
The final Euler array is proved to be reached before using its joint median event. -/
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
section Generic
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2≤P.J) (hNv : 0<P.Nval) (s h : ℝ)
  (score : ℝ→EuclideanSpace ℝ ι→EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)

/-- The actual primitive Gaussian deviation includes a false moment rejection.
No field-error or decision predicate is inserted into the primitive event. -/
theorem dirKLPrimitive_momRej_subset (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf) (hh : 0≤h) (h3 : 3*h≤Real.log 2)
    (σ : DirApproxV3KLSlot P) :
    dirKLAsmRejFlag prior P hJ s h score k Ec σ ⊆
      dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hGs.hJ σ := by
  intro q hq
  cases σ with
  | cache => exact (hq.1.2 (dirKL_decision_cache q)).elim
  | node kk i j => exact (hq.1.2 (dirKL_decision_node q kk i j)).elim
  | validation i j => exact (hq.1.2 (dirKL_decision_validation q i j)).elim
  | startCov =>
    have hf := dirKL_start_rej_subset hGs q.2 q.1 (q.2 .startCov)
      (by simpa using hq)
    exact hf
  | eulerCov l =>
    have hf := dirKL_euler_rej_subset hGf hh h3 l q.2 q.1 (q.2 (.eulerCov l))
      (by simpa using hq)
    exact hf
  | auxCov kk p =>
    have hf := dirKL_aux_rej_subset hGf hh h3 kk p q.2 q.1 (q.2 (.auxCov kk p))
      (by simpa using hq)
    exact hf
end Generic

section Main
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (score : ℝ→EuclideanSpace ℝ (Fin S.data.d)→EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
local notation "P" => schedParams S h
local notation "hJ" => schedParams_two_le_J S h
local notation "hNv" => schedParams_Nval_pos S h
local notation "k" => kSide S dirKLPredTheta
local notation "kn" => knSched S h (dirKLPredTheta/90)
local notation "kl" => klSched S h
local notation "Ω" => EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)
include G hlo hhi

/-- No actually reached moment test can falsely reject outside the source event. -/
theorem dirKLSource_no_mom_rejection {c_rep : ℝ} {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) :
    q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k (S.Ec h) σ := by
  intro hm
  obtain ⟨σ,hr,hf⟩ := mem_iUnion.mp hm
  have gd := dirKLPred_guards G hlo hhi
  have hp := dirKLPrimitive_momRej_subset prior P hJ hNv s h score k kn kn (S.Ec h)
    gd.hGs gd.hGf (S.sched.hF_pos.trans_le hlo).le (S.three_h_le_log_two hlo hhi) σ hf
  exact hq (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨σ,hr,hp⟩))))))

/-- Internal exact-comparison bridge: its last population conclusion is derived
from actual exact-comparison moments and the retained cache bound. -/
theorem dirKLSource_good_of_exactComp {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (X : DirKLExactCompMult prior P hJ s h score kl (S.Ec h) (1/(8*S.L2)) q) :
    q ∈ dirKLPredGood S h prior score s := by
  have gd := dirKLPred_guards G hlo hhi
  refine dirKLSource_good_of_conclusion G hlo hhi prior score s hc hq ?_
  intro hret
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler (Fin.last (schedParams S h).J))
  exact X.eulerConclusion prior (Fin.last _) (S.sched.hF_pos.trans_le hlo) gd.hEc0 gd.hkl.hκ gd.hkl.hK0 gd.hkl.h3κ hcache

/-- Every Euler moment test before the last one accepts, so the entire joint
Euler array actually exists. The proof never assumes the last KL decision. -/
theorem dirKLSource_reach_last_euler {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (X : DirKLExactCompMult prior P hJ s h score kl (S.Ec h) (1/(8*S.L2)) q) :
    q ∈ dirApproxV3KLReach P hJ s h score (.eulerCov (Fin.last (schedParams S h).J)) := by
  have gd := dirKLPred_guards G hlo hhi
  have hg := dirKLSource_good_of_exactComp G hlo hhi prior score s hc hq X
  have hn := dirKLSource_no_mom_rejection G hlo hhi prior score s hq
  have hcache : ‖dirApproxV3Cache score s q.1-Channel.posteriorMean prior s q.1‖≤S.Ec h :=
    dirKLSource_score_of_not_exception G hlo hhi prior score s hc hq .cache (dirKL_reach_cache q)
  have mom (σ : DirApproxV3KLSlot P) (hr : q ∈ dirApproxV3KLReach P hJ s h score σ)
      (hcomp : q ∈ dirKLCompSet prior P hJ s h score σ) : q ∈ dirKLMomDecisionSet P hJ s h score σ := by
    by_contra hm
    cases σ with
    | cache => exact hm (dirKL_decision_cache q)
    | node kk i j => exact hm (dirKL_decision_node q kk i j)
    | validation i j => exact hm (dirKL_decision_validation q i j)
    | startCov =>
      have hs := dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) (hg _ hr).1
      exact hn (mem_iUnion.mpr ⟨_,hr,⟨⟨hs,hm⟩,hcomp⟩⟩)
    | eulerCov l =>
      have hs := dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) (hg _ hr).1
      exact hn (mem_iUnion.mpr ⟨_,hr,⟨⟨hs,hm⟩,hcomp⟩⟩)
    | auxCov kk p =>
      have hs := dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) (hg _ hr).1
      exact hn (mem_iUnion.mpr ⟨_,hr,⟨⟨hs,hm⟩,hcomp⟩⟩)
  have hs : q ∈ dirApproxV3KLDecisionSet P hJ s h score .startCov :=
    mom .startCov (dirKL_reach_startCov q) (X.hstartX.trans X.mS)
  have hall : ∀ l : Fin ((schedParams S h).J+1), q ∈ dirApproxV3KLReach P hJ s h score (.eulerCov l) := by
    intro l
    induction l using (Finite.wellFounded_of_trans_of_irrefl (fun a b : Fin ((schedParams S h).J+1) => a<b)).induction with
    | _ l ih =>
      refine (dirKL_reach_eulerCov_iff q l).2 ⟨hs,fun l' hl' => ?_⟩
      have hm := mom (.eulerCov l') (ih l' hl')
        (X.eulerA prior l' (S.sched.hF_pos.trans_le hlo) gd.hEc0 gd.hkl.hκ gd.hkl.hK0 gd.hkl.h3κ hcache)
      exact dirKL_decision_of_mom (.eulerCov l') hm (by
        intro he
        have heq : l'=Fin.last (schedParams S h).J := by injection he
        have hlt := hl'
        rw [heq] at hlt
        exact (not_lt_of_ge (Fin.le_last l)) hlt |>.elim)
  exact hall (Fin.last (schedParams S h).J)

/-- The old ungated KL rejection flag is excluded only after deriving reach of
its entire array; the source event itself stays gated by actual evaluation. -/
theorem dirKLSource_no_KL_rejection {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) {q : Ω}
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (X : DirKLExactCompMult prior P hJ s h score kl (S.Ec h) (1/(8*S.L2)) q) :
    q ∉ dirKLKLRejFlag prior P s h score kl (1/(8*S.L2)) := by
  intro hf
  have gd := dirKLPred_guards G hlo hhi
  have hr := dirKLSource_reach_last_euler G hlo hhi prior score s hc hq X
  have hp := dirKL_klRejFlag_subset gd.hkl.hκ (S.sched.hF_pos.trans_le hlo).le gd.hkl.h3κ
    (by have := schedParams_two_le_J S h; omega) (hmargin_sched_rej hlo hhi G) gd.hkl.hK0 q hf
  exact hq (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨hr,hp⟩)))))

/-- Written exact-score comparison hypotheses supply the good prefix and
exclude KL false rejection; all scalar margins come from the schedule. -/
theorem dirKLSource_comparison_suppliers {c_rep : ℝ} (hc : c_rep≤dirKLRepConst)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000) :
    q ∈ dirKLPredGood S h prior score s ∧
      q ∉ dirKLKLRejFlag prior P s h score kl (1/(8*S.L2)) := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) := dirKLSourceException_start S h prior score s hq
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
  exact ⟨dirKLSource_good_of_exactComp G hlo hhi prior score s hc hq X,
    dirKLSource_no_KL_rejection G hlo hhi prior score s hc hq X⟩

variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
  (hscore : Measurable (Function.uncurry score))
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
include hprior hscore hass hu

/-- Source-event completeness, including every one-sided nodal derivative.
The only comparison assumptions are the frozen exact-score ones. -/
theorem dirKLSource_completeness_nodes {c_rep : ℝ} (hc : c_rep≤dirKLRepConst) (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLSourceException S h prior score s c_rep)
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000)
    {r' : ℝ} (hr' : r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
        (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  obtain ⟨hg,hkl⟩ := dirKLSource_comparison_suppliers G hlo hhi prior score s hc q hq hstartX hlookX hKLX hauxX
  exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hg
    (dirKLSource_no_mom_rejection G hlo hhi prior score s hq) hkl hstartX hlookX hKLX hauxX hr' hexact
end Main

section LastAndVirtual
variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
  (score : ℝ→EuclideanSpace ℝ (Fin S.data.d)→EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
include G hlo hhi hprior hscore hass hu

/-- Last-coarse acceptance outside actual source exceptions, including h=hF.
Every comparison and exact residual hypothesis follows from the starting moment. -/
theorem lastCoarse_acceptance_approx_source_of_le (GLc : DirKLSchedCalLast S) (h2 : h≤2*S.hF)
    {c_rep : ℝ} (hc : c_rep≤dirKLRepConst)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hm := dirKLSourceException_start S h prior score s hq
  obtain ⟨h1,h2',h3,h4⟩ := lastCoarse_exactComparison_small S prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hm
  exact dirKLSource_completeness_nodes G hlo hhi prior score s hprior hscore umax εsc hass hu hc q hq
    h1 h2' h3 h4 le_rfl (lastCoarse_hexact_nodes G prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hm)

/-- Rejection before the source exception implies an actual virtual failure. -/
theorem rejection_of_virtual_certs_source {cv : ℝ} (hcv0 : 0≤cv) (hcv : cv≤S.X.κ/32000)
    {c_rep : ℝ} (hc : c_rep≤dirKLRepConst)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLSourceException S h prior score s c_rep) (V : VirtualCerts S h prior s q.1 cv) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hcv1 : cv≤1/32000 := by linarith [S.X.κ_le]
  obtain ⟨h1,h2',h3,h4⟩ := virtual_exactComparison_small S prior hlo hhi hcv0 hcv s q.1 V
  exact dirKLSource_completeness_nodes G hlo hhi prior score s hprior hscore umax εsc hass hu hc q hq
    h1 h2' h3 h4 le_rfl (virtual_hexact_nodes prior G hlo hhi hcv0 hcv1 s q.1 V)
end LastAndVirtual
end SqrtDiffusion.Algorithm.DirectApprox
