import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExp
import SqrtDiffusion.Parameters.DirApproxSideScales

/-!
# The good event of the v3 KL assembly: instantiation at the schedule from `DirApproxV3KLAsmExpInputs`

`docs/implementation/T5-v3-good-event.md`.  Glue only: this module is the only one of the `DirApproxV3KLGood*` family that imports `DirApproxV3KLAsmExp`
(read only).  It shows that the chain hypotheses `DirKLChain` of the deterministic inclusions are exactly what the exponent-`ϑ` assembly structure
`DirApproxV3KLAsmExpInputs` already provides (the same inputs as `dirKLAsm_rounds_sched_exp`), and derives the small-step facts of `DirKLGoodNum`
from the schedule.

* `dirKLGood_chain_of_expInputs`: `DirKLChain` at the schedule;
* `dirKLGood_small_step`: `3h ≤ 1/65` and `e^{3h} ≤ 1 + 1/2048` for `S.hF ≤ h ≤ S.hC`;
* `dirKLGoodNum_of_expInputs`: `DirKLGoodNum` from `A` and the remaining scalar hypotheses (the anchor radii, the starting event `(1/32, 16 d₁)`, the side family);
* `dirKLGoodIncl_of_expInputs`: the deterministic inclusions for the schedule.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData

section Glue

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **The chain hypotheses at the schedule** from the exponent-`ϑ` assembly inputs (the data of `dirKLAsm_rounds_sched_exp`). -/
theorem dirKLGood_chain_of_expInputs (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) :
    SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ S.L2 S.d1 h S.A.cRho (schedParams S h) A.k A.kn (S.Ec h) (S.epsN h) A.kl := by
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
  obtain ⟨hEc, hδ, hrate⟩ := S.margins hlo hhi
  rw [A.hNJ] at hδ hrate
  have hρ : (schedParams S h).ρ = rhoJ S.A.cRho (N + 1) := by
    show Predictor.rhoJ S.A.cRho S.J = _
    rw [A.hNJ]
  have hrate' : A.kl.k0 (schedParams S h) h + 6 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h)
      (S.epsN h) * Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius (N + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤ 4 / S.L2 := by
    have := A.hk0
    linarith
  exact
    { hPJ := A.hNJ
      p := p
      hC := S.X.Cstar_ge
      hc0 := S.A.cRho_pos.le
      hc1 := A.hcρJ
      hρ := hρ
      hκ := S.X.κ_le
      hstart_exp := A.hstart_exp
      hexp_chain := A.hexp_chain
      hκn := A.hκn
      hcn0 := A.hcn0
      hcn := A.hcn
      hEc := hEc
      hδ := hδ
      hrate := hrate'
      hεn := S.epsN_nonneg h
      hKn := A.hKn
      hεnB := A.hεnB }

/-- **The step size is small**: `3h ≤ 1/65` and `e^{3h} ≤ 1 + 1/2048` for `h_f ≤ h ≤ h_c` (`h² 𝔡₁ ≤ 1/𝔏₂⁵` from `S.scale`, `𝔏₂ ≥ 418560`). -/
theorem dirKLGood_small_step (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    3 * h ≤ 1 / 65 ∧ Real.exp (3 * h) ≤ 1 + 1 / 2048 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have p0 := S.scale hlo hhi
  have hL := S.L2_ge_side
  have hsq : h ^ 2 ≤ 1 / S.L2 ^ 5 := by
    have h1 := p0.step_square
    have h2 := p0.intrinsic
    have : h ^ 2 * 1 ≤ h ^ 2 * S.d1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hL5 : (418560 : ℝ) ^ 5 ≤ S.L2 ^ 5 := by gcongr
  have hsq' : h ^ 2 ≤ 1 / 418560 ^ 5 := hsq.trans (one_div_le_one_div_of_le (by norm_num) hL5)
  have h3 : 3 * h ≤ 1 / 100000 := by
    have hc : (1 : ℝ) / 418560 ^ 5 ≤ (1 / 300000) ^ 2 := by norm_num
    nlinarith
  refine ⟨by linarith, ?_⟩
  have := (Real.exp_bound_div_one_sub_of_interval' (x := 3 * h) (by linarith) (by linarith)).le
  calc Real.exp (3 * h) ≤ 1 / (1 - 3 * h) := this
    _ ≤ 1 + 1 / 2048 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith

/-- **`(e^{3h} - 1) E_c ≤ 1`** from the chain (`hδ`: `(e^{3h} - 1) E_c + 2 C_* e^{c_ρ} J² h B ≤ δ ≤ 1/4`). -/
theorem dirKLGood_small_cache (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    (Real.exp (3 * h) - 1) * S.Ec h ≤ 1 := by
  have C := dirKLGood_chain_of_expInputs S prior μ s score A hlo hhi
  have hB0 := dirKLGood_dataBound_nonneg C (S.Ec_nonneg h)
  have hδ := C.hδ
  have hδq := dirKLGood_delta_le_quarter C.p
  have hC := C.hC
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hr : 0 ≤ 2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
      dirWireDataBound N S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) := by
    have : 0 ≤ (schedParams S h).Cstar := by linarith
    positivity
  linarith

/-- **The anchor radius at the schedule**: `385 √(17 𝔡₁) + 2 E_c ≤ √𝔡₂ / 2` (`startMoment_anchor_margin`: `E_c ≤ √𝔡₁`, `𝔡₂ = 𝔏₂ 𝔡₁`, `𝔏₂ ≥ 104⁸`), so every radius
`R ≥ √𝔡₂/2` (the schedule has `R = √𝔡₂`) satisfies the anchor condition of the deterministic inclusions. -/
theorem dirKLGood_anchor_radius (hhi : h ≤ S.hC) {R : ℝ} (hR : Real.sqrt S.d2 / 2 ≤ R) :
    385 * Real.sqrt (17 * S.d1) + 2 * S.Ec h ≤ R := by
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hL2 : (10200000 : ℝ) ≤ S.L2 := by
    have h1 := S.L1_ge
    have h2 := S.L1_pow_eight_le_L2
    have h3 : (104 : ℝ) ^ 8 ≤ S.L1 ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    have : (10200000 : ℝ) ≤ 104 ^ 8 := by norm_num
    linarith
  have hd2 : 10200000 * S.d1 ≤ S.d2 := by
    rw [S.d2_eq]
    exact mul_le_mul_of_nonneg_right hL2 (by linarith)
  have hE : S.Ec h ≤ Real.sqrt S.d1 := by
    have h1 := S.Ec_le hhi
    have htol := S.sched.retainedCal_tolerance_le_d2 h
    have hL2p := S.L2_pos
    have h2 : S.tol h / S.L2 ≤ S.d1 := by
      rw [div_le_iff₀ hL2p]
      have htol' : S.tol h ≤ S.d2 := htol
      rw [S.d2_eq] at htol'
      linarith
    have h3 : Real.sqrt (S.tol h / S.L2) ≤ Real.sqrt S.d1 := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt (S.tol h / S.L2) / S.L2 ≤ Real.sqrt (S.tol h / S.L2) :=
      div_le_self (Real.sqrt_nonneg _) (by linarith)
    linarith
  exact (startMoment_anchor_margin (d₁ := S.d1) (d₂ := S.d2) (E := S.Ec h) (by linarith) hE hd2).trans hR

/-- **`DirKLGoodNum` at the schedule** from the exponent-`ϑ` assembly inputs: the small-step facts and `(e^{3h} - 1) E_c ≤ 1` are derived; the starting event
`(1/32, 16 d₁)`, the side family `(c_f, K_f)` and the anchor radii `R ≥ √𝔡₂/2` are the remaining scalar hypotheses (`dirKLGood_anchor_radius`). -/
theorem dirKLGoodNum_of_expInputs (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hstart32 : 1 / 32 ≤ A.k.cs ∧ A.k.Ks ≤ 16 * S.d1)
    (hcf : A.k.cf ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1)) (hKf : 16 * S.d1 ≤ A.k.Kf)
    (hRs : Real.sqrt S.d2 / 2 ≤ A.k.R) (hRn : Real.sqrt S.d2 / 2 ≤ A.kn.R) (hRv : Real.sqrt S.d2 / 2 ≤ A.kv.R) :
    DirKLGoodNum h S.d1 (S.Ec h) A.k A.kn A.kv where
  hd1 := S.sched.common.one_lt_d1.le
  hh := (S.sched.hF_pos.trans_le hlo).le
  h3 := (dirKLGood_small_step S hlo hhi).1
  h3e := (dirKLGood_small_step S hlo hhi).2
  hsmall := dirKLGood_small_cache S prior μ s score A hlo hhi
  hstart32 := hstart32
  hcf := hcf
  hKf := hKf
  hRs := dirKLGood_anchor_radius S hhi hRs
  hRn := dirKLGood_anchor_radius S hhi hRn
  hRv := dirKLGood_anchor_radius S hhi hRv

/-- **The obstruction at `schedKLParams`**: the forward KL stage of the schedule has `c₀ = 1/32` (`schedKLParams`), while the exponential moment at the Euler points that follows
from the starting event is at most `(1/131) · 16 d₁/(40 d₁ + 1218) < 2/655 < 1/32` for every `d₁ ≥ 0` (exponent preservation of `lem:forward-posterior-moments`, level `16 d₁`).
Hence the localization `dirKLKLLocFull` of the last Euler slot at `c₀ = 1/32` is not obtainable BY THIS ROUTE (this lemma only proves the real inequality, i.e. that the hypothesis `hc0` of
`dirKLGoodIncl_of_expInputs` fails at `schedKLParams`; it is not a proof that no route exists).  The fix is to retune `kl.c₀`: by the review, `c₀ ≤ 1/131` suffices at the KL stage's level `C₀·D = 12 d₂` (via `forwardPreserving_thirtyTwo` and `mono_budget`), while `≤ 1/10400` is the cap of the level-`16 d₁` side family. It changes `DirKLKLGuards.hB`, `schedKLGuards` and the precision condition. -/
theorem dirKLGood_schedKL_c0_obstruction {d1 : ℝ} (hd1 : 0 ≤ d1) :
    ¬ ((1 : ℝ) / 32 ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) := by
  intro h
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- **The deterministic inclusions at the schedule** (`DirKLGoodIncl`) from the exponent-`ϑ` assembly inputs, the scalar hypotheses of `dirKLGoodNum_of_expInputs`
and the numerical conditions of the forward KL localization. -/
theorem dirKLGoodIncl_of_expInputs (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (Num : DirKLGoodNum h S.d1 (S.Ec h) A.k A.kn A.kv)
    (hκs : A.kl.κ ≤ A.k.cs) (hKs : A.k.Ks ≤ A.kl.K0)
    (hcache2 : S.Ec h ^ 2 ≤ A.kl.d1) (hd1L : A.kl.d1 ≤ A.kl.L)
    (hcov : 3 * ((schedParams S h).κmom * (schedParams S h).L) ≤ A.kl.L)
    (hnodeL : 11 * ((schedParams S h).κmom * (schedParams S h).L) ≤ A.kl.L)
    (hc0 : A.kl.c0 ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (hD : 16 * S.d1 ≤ A.kl.C0 * A.kl.D)
    (hprec : ∀ j : Fin ((schedParams S h).J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) (schedParams S h).a
        (schedParams S h).J j * 2 ^ 2 * A.kl.D ≤
      Posterior.conditioningPrecisionThreshold (A.kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (A.kl.c0 / 2) (A.kl.C0 + A.kl.c0) A.kl.rate)) :
    DirKLGoodIncl prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k A.kn A.kv
      (S.Ec h) A.kl :=
  dirKLGoodIncl_of_chain (dirKL_hN_exp S prior μ s score A) (dirKLGood_chain_of_expInputs S prior μ s score A hlo hhi) Num
    hκs hKs hcache2 hd1L hcov hnodeL hc0 hD hprec

/-- **The probability of the bad event `Goodᶜ ∩ Acc` at the schedule** (`dirKL_probGood_compl_le` with the fields of `DirApproxV3KLAsmExpInputs`).  The remaining hypotheses
are the deterministic inclusions `I` (`dirKLGoodIncl_of_expInputs`), the starting localization data (`hcs`, `hKs`, the intrinsic dimension bound `hd`), `hdomW`
(domination of every evaluation on `dirKLGoodRetE`, replacing `A.fail.hdom` whose retained event carries the strong localization at the last Euler slot) and the
probability of `RetAllᶜ`, which is kept in the bound. -/
theorem dirKL_probGood_compl_le_exp [IsFiniteMeasure μ] (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC)
    (I : DirKLGoodIncl prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k A.kn A.kv
      (S.Ec h) A.kl)
    {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) δ prior.support ≤ dstar) (hp : 0 ≤ p)
    (hcs : A.k.cs = 1 / 32) (hKs : A.k.Ks = 16 * (dstar + p))
    (hdomW : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        (dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k A.kn A.kv
          (S.Ec h) A.kl A.fail.RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e) ≤
      ENNReal.ofReal A.fail.Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
        ((dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          A.k A.kn A.kv (S.Ec h) A.kl)ᶜ ∩
          dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score) ≤
      ENNReal.ofReal (Real.exp (-p)) +
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) A.k σ + dirKLNodeBudgetSum (schedParams S h) A.kn +
        dirKLValBudgetSum (schedParams S h) A.kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
      (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * A.fail.Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        A.fail.εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (A.fail.Cn * Real.exp (1 + A.fail.c / (2 * A.fail.L) +
          A.fail.traceBudget / 2)) * (1 + A.fail.Bδ) * (S.L2 ^ 2 / (S.c.ca * A.fail.ϑ ^ 2)))) *
        S.sched.barH h * A.fail.εsc ^ 2 / S.eta)) +
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d))) A.fail.RetAllᶜ :=
  dirKL_probGood_compl_le S (S.sched.hF_pos.trans_le hlo).le (S.three_h_le_log_two hlo hhi)
    (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score A.hscore s A.k A.kn A.kv (S.Ec h) A.kl I A.hmu hδ hu0 hd
    hp hcs hKs A.hGs A.hGf A.hGn A.hGv A.hkl A.hkc A.hknc A.hkvc A.hEcK A.fail.RetAll A.fail.umax A.fail.εsc A.fail.hass
    A.fail.hu A.fail.hCd hdomW A.fail.L A.fail.c A.fail.Cn A.fail.traceBudget A.fail.Bδ A.fail.ϑ A.fail.hL A.fail.hc0
    A.fail.hCn A.fail.hT A.fail.hB A.fail.hϑ A.fail.hη A.fail.barX A.fail.hb A.fail.hyp A.fail.hRet

end Glue

end SqrtDiffusion.Algorithm.DirectApprox
