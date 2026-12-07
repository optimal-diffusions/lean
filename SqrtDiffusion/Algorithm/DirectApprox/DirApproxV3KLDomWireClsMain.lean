import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsNom

/-!
# `hnom` for every evaluation from `DirKLRowCerts`; the last coarse scale

`docs/implementation/T5-v3-dom-wire-cls.md`.

* `dirKL_hnom_of_rows`: the hypothesis `hnom` of `dirKL_hdomW_of_comparison_derived` (the exact-score comparison `(μ.restrict T_e).map (T_e-map) ≤ C_e q_{u_e}`) for every
  evaluation `e` other than the cache: the starting probes with `T_e = univ`, the Euler points and round-0 nodes with the starting certificates `R0Start` (`dirKLStartSet`), the late
  evaluations with the certified sets `T_{row e}` of `DirKLRowCerts`.
(The last-coarse supplier `lastCoarse_rhoGood_exp_gen` and `DirKLCertSet.ofLastCoarse` are in `DirApproxV3KLDomWireClsCert`.)
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.RhoJ.ExpG (RhoGood)
universe u

section HnomRows

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`hnom` for every evaluation** (the exact-score comparison of `prop:approximate-exact-counterpart`(a)): the Euler points and the nodes of round `0` from the starting
certificates `R0Start` alone (`dirKLStartSet`, `dirApproxR0_eulerMap_domination`), the auxiliary points, the nodes of round `≥ 1` and the validation nodes from the certified
sets by rows `R : DirKLRowCerts`. -/
theorem dirKL_hnom_of_rows {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hJ : 2 ≤ (schedParams S h).J)
    (hNv : 0 < (schedParams S h).Nval) (hKJ : (schedParams S h).K ≤ (schedParams S h).J)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (s : ℝ) {ϑ : ℝ} (R : DirKLRowCerts S h cρ prior s ϑ)
    (μ : Measure (EuclideanSpace ℝ ι)) (hmu : μ ≤ Channel.outputLaw prior s) :
    ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      (μ.restrict (dirKLSsetRows (schedParams S h) (dirKLStartSet S h prior s) R.set e)).map
          (dirKLExactMap prior (schedParams S h) hJ hNv s h cρ hKJ e) ≤
        ENNReal.ofReal (dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e) •
          Channel.outputLaw prior (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h e.1) := by
  intro e he
  have hh0 : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3 := S.three_h_le_log_two hlo hhi
  have hEu : ∀ τ ∈ Icc (0 : ℝ) (3 * h),
      (μ.restrict (dirKLStartSet S h prior s)).map (Posterior.eulerMap prior s τ) ≤
        ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + τ) := fun τ hτ =>
    dirApproxR0_eulerMap_domination prior s h S.X.Cstar (S.tol h) S.L2 S.d1 (S.scale hlo hhi) h3 hprior
      (dirKLStartSet S h prior s) (measurableSet_dirKLStartSet S h prior s) (fun z hz => hz) μ hmu τ hτ
  obtain ⟨σ, i⟩ := e
  cases σ with
  | cache => exact absurd rfl he
  | startCov =>
    show (μ.restrict univ).map id ≤ ENNReal.ofReal 1 • Channel.outputLaw prior s
    rw [Measure.map_id, ENNReal.ofReal_one, one_smul, Measure.restrict_univ]
    exact hmu
  | eulerCov l =>
    obtain ⟨hl0, hlh, -, -⟩ := dirKLGood_euler_time_bounds (schedParams S h) hh0.le l.succ
    exact hEu _ ⟨hl0, hlh⟩
  | auxCov kk pt =>
    have := dirKL_aux_dom S cρ prior hlo hhi hprior s R.theta_lo R.theta_hi (R.set kk.val) (R.meas _) kk.val
      (by have := kk.2; change kk.val < S.J at this; omega) (R.good _ (by have := kk.2; change kk.val < S.J at this; omega))
      μ hmu ⟨kk.val, kk.2⟩ le_rfl pt
    exact this
  | node kk i' j =>
    have hn := dirApproxCoarseNode_mem' (schedParams S h) s h hJ hh0 i' j
    have hkk : kk.val < S.J := kk.2
    show (μ.restrict (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1))).map
        (canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i' j)) ≤
      ENNReal.ofReal (dirKLCandConst S) • Channel.outputLaw prior (coarseNode hJ s h i' j)
    by_cases hk0 : kk.val = 0
    · have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) = dirKLStartSet S h prior s := by
        simp [hk0]
      rw [hset]
      have e0 : canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i' j) =
          eulerMap prior s (coarseNode hJ s h i' j - s) := by
        rw [hk0]; exact dirApproxR0_canonical_eq_eulerMap prior hJ s h _
      rw [e0]
      have := hEu (coarseNode hJ s h i' j - s) ⟨by linarith [hn.1], by linarith [hn.2]⟩
      rw [add_sub_cancel] at this
      exact smul_outputLaw_mono (exp_one_le_dirKLCandConst S) this
    · have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) = R.set (kk.val - 1) := by
        simp [hk0]
      rw [hset]
      exact dirKL_round_dom S cρ prior hlo hhi hprior s R.theta_lo R.theta_hi (R.set (kk.val - 1)) (R.meas _) (kk.val - 1)
        (by omega) (R.good _ (by omega)) μ hmu kk.val (by omega) (by omega) le_rfl _ hn
  | validation i' j =>
    have hn := dirApproxValNode_mem (schedParams S h) hNv s h hJ hh0 i' j
    exact dirKL_round_dom S cρ prior hlo hhi hprior s R.theta_lo R.theta_hi (R.set (S.J - 1)) (R.meas _) (S.J - 1)
      (by omega) (R.good _ (by omega)) μ hmu S.J le_rfl (by have h2 : 2 ≤ S.J := hJ; omega) le_rfl _ hn

end HnomRows

end SqrtDiffusion.Algorithm.DirectApprox
