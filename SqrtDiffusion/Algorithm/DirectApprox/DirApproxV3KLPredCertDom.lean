import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertFail

/-!
# `prop:predictor-certificate` (ii): domination of the query law on the retained events, for a general restricted measure of starting points

`docs/implementation/T5-v3-predcert.md`.  `dirKLPred_hdomW`: for every `S : DirApproxSchedData` with `DirKLSchedCal S`, `κ ≤ 1/64`, `κ_mix ≤ 1`, every coarse step size `h_f ≤ h ≤ h_c`, every
prior with finite second moment and every restricted measure `μ ≤ q_s` of starting points, the restricted query law of every score evaluation of the forward KL program, on the retained event
`dirKLGoodRetE … RetAll e` with any retention event `RetAll` contained in the Gaussian retention clauses `dirKLRetOwnAll`, is at most `C_dom q_{u_e}`, `C_dom = C_cand e²`
(`dirKL_hdomW_of_comparison_derived`, with the scalar guards of `dirKL_schedule_guards` and the certified sets and retention clause of the propagation `lem:propagation`).
No hypothesis on the score is used.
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
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

/-- The exponent `ϑ = 1/10400` of the side family and of the certificates `RhoGood` (admissible: `10⁻⁶ ≤ ϑ ≤ 1/330`). -/
def dirKLPredTheta : ℝ := 1 / 10400

section Retained

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The retention clause of the certified sets `T_m = {z | RhoGood … z m}` for every retention event `RetAll`**: `dirKLRowRetained_propag` does not use the retention event (only the
retained histories), so it holds with any `RetAll`. -/
theorem dirKLRetained_propag_gen (S : DirApproxSchedData) {h : ℝ} (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s : ℝ)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b R' : ℝ} (hb : b = S.L2)
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (Num : DirKLGoodNum h S.d1 Ec k kn kv)
    {c R : ℝ} (G : DirKLPropagGuards (N := N) S h k kl cρ Ec εn R c)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    {ϑr : ℝ} (hϑr0 : RhoJ.ExpG.thetaLo ≤ ϑr)
    (hϑr : ϑr ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι)) :
    ∀ e : DirApproxV3KLEval (schedParams S h), dirKLLate (schedParams S h) e →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e,
        q.1 ∈ (dirKLPropagRowCerts S h cρ prior s ϑr hϑr0 (thetaStar_le_thirtysecond Num.hd1 hϑr)).set
          (dirKLRow (schedParams S h) e) := by
  intro e he q hq
  obtain ⟨⟨⟨hret, -⟩, -⟩, -⟩ := hq
  obtain ⟨σ, i⟩ := e
  have hmain : ∀ m : ℕ, m ≤ (schedParams S h).K →
      (∀ τ, DirKLPre (schedParams S h) m τ → τ < σ) →
      q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr m := by
    intro m hm hτσ
    exact dirKL_rhoGood_of_prefix prior S hJ hNv hKJ hh6 score s k kn kv Ec εn kl hN hb C Dh Num G hδaux hϑr0 hϑr m hm q
      (fun τ hτ => hret.2 τ (hτσ τ hτ)) (fun τ hτ => hret.1 τ (hτσ τ hτ))
  cases σ with
  | cache => exact absurd he id
  | startCov => exact absurd he id
  | eulerCov l => exact absurd he id
  | node kk i' j =>
    have hk : 0 < kk.val := he
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr (kk.val - 1)
    exact hmain _ (by have := kk.2; omega) (fun τ hτ => dirKLPre_lt_node τ (dirKLPre_mono (by omega) hτ) kk rfl i' j)
  | auxCov kk pt =>
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr kk.val
    exact hmain _ kk.2.le (fun τ hτ => dirKLPre_lt_aux τ hτ kk rfl pt)
  | validation i' j =>
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr ((schedParams S h).K - 1)
    exact hmain _ (by omega) (fun τ hτ => dirKLPre_lt_validation τ (dirKLPre_mono (by omega) hτ) i' j)

end Retained

section Dom

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)
include G hlo hhi hκ hκmix hprior hscore hmu

/-- **`hdomW` for the schedule: `μ_u^res ≤ C_dom q_u` for every score evaluation of the coarse step** (`eq:query-domination`; `prop:approximate-exact-counterpart`(a) and
`lem:propagation`(d)).  Constants: `ϑ = 1/10400`, `L = 𝔏₁`, `c = 1`, `C_dom = C_cand e²`.  The retention event `RetAll` is any event contained in the Gaussian retention clauses of the own
draws. -/
theorem dirKLPred_hdomW
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (hRetAll : ∀ q ∈ RetAll, ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      DirKLRetOwn prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h S.A.cRho
          (hKJ_sched G hlo hhi) e) S.L1 1 e q) :
    ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e) ≤
      ENNReal.ofReal (dirKLCandConst S * Real.exp 2) • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e) := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have hL : 0 < S.L1 := S.L1_pos
  have hLc1 : (1 : ℝ) / S.L1 ≤ 1 := by
    have := S.L1_ge
    rw [div_le_one hL]; linarith
  have Gd := dirKL_schedule_guards G hlo hhi h0 h1 (L := S.L1) (c := 1) (Cd := dirKLCandConst S * Real.exp 2) hL one_pos
    le_rfl hLc1 le_rfl
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hϑr0 : RhoJ.ExpG.thetaLo ≤ dirKLPredTheta :=
    (by unfold RhoJ.ExpG.thetaLo; norm_num : RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans h0
  have hϑr : dirKLPredTheta ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1) := Gd.Num.hcf
  have hPG := dirKLPropagGuards_of_schedule S hh hlo hhi hκ hκmix (Ec_le_epsN' hlo hhi G) (kSide S dirKLPredTheta)
    (klSched S h) Gd.hk0 (show 1 / 10400 ≤ (kSide S dirKLPredTheta).cf from le_rfl) (hNJ S).symm
  set R := dirKLPropagRowCerts S h S.A.cRho prior s dirKLPredTheta hϑr0 (thetaStar_le_thirtysecond Gd.Num.hd1 hϑr) with hR
  have hret := dirKLRetained_propag_gen S S.A.cRho prior s (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    Gd.hKJ Gd.hh6 score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
    (S.Ec h) (S.epsN h) (klSched S h) Gd.hN rfl (R' := RsSched S h (dirKLPredTheta / 90)) Gd.chain Gd.disp Gd.Num hPG
    Gd.hδaux hϑr0 hϑr RetAll
  have hnom := dirKL_hnom_of_rows S S.A.cRho prior hlo hhi (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
    Gd.hKJ hprior s R μ hmu
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have hcspos : 0 < (kSide S dirKLPredTheta).cs := by show (0 : ℝ) < 1 / 32; norm_num
  have hKs0 : 0 ≤ (kSide S dirKLPredTheta).Ks := by
    show 0 ≤ 16 * S.d1
    have := S.sched.common.one_lt_d1; linarith
  have hqS' : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) RetAll e,
        q.1 ∈ dirKLSsetRows (schedParams S h) (dirKLStartSet S h prior s) R.set e := by
    intro e he q hq
    have hstart : ∀ hes : e.1 ≠ .startCov, q.1 ∈ dirKLStartSet S h prior s := fun hes =>
      dirKL_hqS_of_startSet prior Gd.Num (dirKLStartSet S h prior s)
        (fun z h1 h2 => dirKLStartSet_of_cert S h prior s h1 h2) RetAll e he hes q hq
    obtain ⟨σ, i⟩ := e
    cases σ with
    | cache => exact absurd rfl he
    | startCov => exact mem_univ _
    | eulerCov l => exact hstart (by nofun)
    | node kk i' j =>
      by_cases hk0 : kk.val = 0
      · show q.1 ∈ (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1))
        have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) =
            dirKLStartSet S h prior s := by simp [hk0]
        rw [hset]
        exact hstart (by nofun)
      · have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) =
            R.set (kk.val - 1) := by simp [hk0]
        show q.1 ∈ (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1))
        rw [hset]
        exact hret ⟨.node kk i' j, i⟩ (Nat.pos_of_ne_zero hk0) q hq
    | auxCov kk pt => exact hret ⟨.auxCov kk pt, i⟩ trivial q hq
    | validation i' j => exact hret ⟨.validation i' j, i⟩ trivial q hq
  have hC0 : ∀ e, 0 ≤ dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e := by
    intro e
    obtain ⟨σ, i⟩ := e
    have h1 := (Real.exp_pos 1).le
    have h2 := (Real.exp_pos (3 / 2)).le
    have h3 : 0 ≤ dirKLCandConst S := (Real.exp_pos _).le
    cases σ <;> simp [dirKLC0, h1, h2, h3]
  exact dirKL_hdomW_of_comparison_derived prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
    score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
    (klSched S h) S.d1 hscore μ hmu Gd.hN Gd.chain Gd.disp Gd.Num Gd.hKJ Gd.hh6 hp2 Gd.hcfpos hcspos ha Gd.hEc0 hKs0
    RetAll S.L1 1 (dirKLCandConst S * Real.exp 2) hL one_pos Gd.hCd1
    (dirKLSsetRows (schedParams S h) (dirKLStartSet S h prior s) R.set)
    (measurableSet_dirKLSsetRows _ (measurableSet_dirKLStartSet S h prior s) R.meas)
    (dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S)) hC0 hnom hqS'
    Gd.hδnode Gd.hδaux hRetAll Gd.hmargin Gd.hCdom

end Dom

end SqrtDiffusion.Algorithm.DirectApprox
