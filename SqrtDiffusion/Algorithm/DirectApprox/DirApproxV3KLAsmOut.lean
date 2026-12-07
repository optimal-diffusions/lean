import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmRounds
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3Mom
import SqrtDiffusion.Algorithm.Execution.FineTrajectoryJeffreys
import SqrtDiffusion.Algorithm.Execution.FineEulerNominal

/-!
# End-to-end assembly (v3, forward KL), item (i): the consequences of the induction output

`docs/implementation/T5-v3-assembly.md`, Section 1 (i), item 3 and 4 and defect (b).  Everything here is generic in `(z, m̂, F, prev)` and
deterministic; the program objects enter through `dirKLRowField`, `dirKLPrev` (`DirApproxV3KLAsmCert.lean`).

* `dirKL_cov_le_of_expMoment`: the Frobenius norm of the posterior covariance is at most `D/θ` under `PosteriorExpMoment … θ D`;
* `dirKL_startup_cert` (**defect (b)**: replaces the v2 field `startup_cert`): on the startup interval `[s, s + τ_0]` every iterate is the
  computed Euler curve `z + (e^{u-s} - 1) m̂`, whose exponential moment and covariance are *proved* from the forward moments
  (`startMoment_at_computed_point`, exponent `1/1536`, level `6545 d_1`, from the starting event `(1/32, 16 d_1)` and the cache error);
* `dirKL_panel_cert`, `dirKL_cert_all`: the real-time bounds along every iterate `Z^{[k]}`, on the panels from `T_k`
  (`dirWire_node_moment`) and on the startup interval from `dirKL_startup_cert`;
* `dirKL_displacement`: the computed iterates are within `(56/3) h ε_n` of the exact-score iterates and `m_u` is Lipschitz between them
  (`dirDom_coarse_displacement`, `dirDom_lipschitz_of_cert`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Cov

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The covariance from the exponential moment**: `‖C_u(x)‖_F ≤ tr C_u(x) ≤ D/θ`. -/
theorem dirKL_cov_le_of_expMoment {u : ℝ} {x : EuclideanSpace ℝ ι} {θ D : ℝ} (hθ : 0 < θ)
    (hm : PosteriorExpMoment prior u x θ D) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ D / θ := by
  classical
  have h1 := posteriorTrace_le_of_expMoment prior hθ hm
  have h2 := Tests.psd_frobenius_le_trace (Posterior.channelCovMat prior u x)
    (Posterior.channelCovMat_posSemidef prior u x)
  have h3 := Posterior.trace_channelCovMat prior u x
  exact h2.trans (by rw [h3]; exact h1.2)

end Cov

section Startup

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N)

/-- On the startup interval every iterate is the computed Euler curve. -/
theorem dirKL_prev_on_startup {s h : ℝ} (hh : 0 < h) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (k : ℕ) {u : ℝ} (hu : u ∈ Icc s (s + directCoarseStartup (N + 1) h)) :
    prev k u = directEulerCurve s z mhat u := by
  cases k with
  | zero => rw [hprev0]
  | succ k =>
    rw [hprevS k]
    exact directCoarseUpdate_on_startup (by omega : 2 ≤ N + 1) s hh _ _ _ _ hu

/-- **The certificate on the startup interval from the forward moments (defect (b)).**  From the starting event
`PosteriorExpMoment prior s z (1/32) (16 d₁)`, the cache error `E_c`, and `3h ≤ 1/65`, `(e^{3h} - 1) E_c ≤ 1`, every iterate at every
time of `[s, s + τ_0]` has the exponential moment `(c, K_n)` (any `c ≤ 1/1536`, `K_n ≥ 6545 d₁`) and covariance
`≤ 6545 d₁ · 1536 ≤ 632·12 L_h`. -/
theorem dirKL_startup_cert {s h : ℝ} (hh : 0 < h) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    {d1 Ec c Kn L : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (h3 : 3 * h ≤ 1 / 65)
    (hsmall : (Real.exp (3 * h) - 1) * Ec ≤ 1) (hc : c ≤ momExp) (hK : momLevel d1 ≤ Kn)
    (hcov : momLevel d1 / momExp ≤ 632 * (12 * L)) :
    ∀ k, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (prev k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (prev k u))) ≤ 632 * (12 * L) := by
  intro k u hu
  rw [dirKL_prev_on_startup hN hh z mhat F prev hprev0 hprevS k hu]
  have hst := directCoarseStartup_le_half (by omega : 2 ≤ N + 1) hh
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτh : u - s ≤ 3 * h := by linarith [hu.2]
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hexp : Real.exp (u - s) - 1 ≤ Real.exp (3 * h) - 1 := by
    have := Real.exp_le_exp.2 hτh
    linarith
  have hsm : (Real.exp (u - s) - 1) * Ec + ‖(0 : EuclideanSpace ℝ ι)‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hexp hEc0
    simp only [norm_zero, add_zero]
    linarith
  have hm := startMoment_at_computed_point prior s (u - s) h z (0 : EuclideanSpace ℝ ι) mhat hd1 hstart hτ0 hτh h3
    hcache (le_refl _) hsm
  have e : s + (u - s) = u := by ring
  rw [e] at hm
  have ep : z + (Real.exp (u - s) - 1) • mhat + (0 : EuclideanSpace ℝ ι) = directEulerCurve s z mhat u := by
    unfold directEulerCurve; simp
  rw [ep] at hm
  have hmom := hm.1
  have hm1536 : (0 : ℝ) < momExp := momExp_pos
  refine ⟨(hmom.mono hc).mono_budget hK, ?_⟩
  exact (dirKL_cov_le_of_expMoment prior hm1536 hmom).trans hcov


variable {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

include p in
/-- **The certificate on the startup interval from `T_0` (the computed Euler curve as a uniformly weighted hull).**  For every iterate `k` and every
time `u ∈ [s, s + τ_0]`, `Z^{[k]}(u) = z + (e^{u-s} - 1) m̂` has the exponential moment bound `(c, K_n)` (`c ≤ 1/2880`) and
`‖C_u‖_F ≤ 632·12 L_h`: at `u = s` from `T_0` itself (`exp_start`, `cov_start`), for `u > s` from `directComputed_euler_exp_moment` and
`directComputed_euler_covariance_le` (the delivered computed-hull theorems), with the startup margins `ht`, `hΔ` of the schedule
(`startup_margins`).  No field: this replaces `startup_cert` of the v2 assembly. -/
theorem dirKL_startup_cert_T0 (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (Ec : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hT0 : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat (fun _ _ => 0)) (12 * L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar))
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) (hd1 : 1 ≤ d1)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (1 / 32) / (16 * d1))
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤
      eulerTiltCommonRadius (1 / 32) / Real.sqrt (16 * d1))
    {c Kn : ℝ} (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) + Ec ^ 2 ≤ Kn) :
    ∀ k, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (prev k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (prev k u))) ≤ 632 * (12 * L) := by
  intro k u hu
  have hh := p.step_pos
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hρpos : 0 < rhoJ cρ (N + 1) := by
    show 0 < 1 + cρ / ((N + 1 : ℕ) : ℝ)
    linarith [hr.1]
  have hδ0 := p.delta_nonneg
  have hL0 : 0 < L := by have := hT0.scale_pos; linarith
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hK16 : 16 * d1 ≤ Kn := by
    have hb : 6 * (16 * d1) ≤ positiveTrajectoryBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) := by
      unfold positiveTrajectoryBudget
      nlinarith [mul_nonneg hT0.Q_nonneg hT0.scale_pos.le, sq_nonneg (coarseTrajectoryDelta (N + 1) b h L Cstar)]
    unfold retainedTrajCCBudget at hKn
    nlinarith [sq_nonneg Ec, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  by_cases hus : u = s
  · subst hus
    rw [dirKL_prev_on_startup hN hh z mhat F prev hprev0 hprevS k hu, directEulerCurve_self]
    refine ⟨(hT0.exp_start.mono (hcn.trans (by norm_num))).mono_budget hK16, ?_⟩
    have := hT0.cov_start
    nlinarith
  · have hst : s < u := lt_of_le_of_ne hu.1 (Ne.symm hus)
    have hst2 := directCoarseStartup_le_half (by omega : 2 ≤ N + 1) hh
    have hth : u ≤ s + h := by linarith [hu.2]
    rw [dirKL_prev_on_startup hN hh z mhat F prev hprev0 hprevS k hu]
    have hguard := p.computed_tilt_guard hδ0 le_rfl hEc
    have h3 := p.computed_three_h_le_log_two
    refine ⟨?_, ?_⟩
    · have := directComputed_euler_exp_moment (prior := prior) (J := N + 1) (by omega) hh h3 (by linarith) hρpos hst hth
        hT0 hcache hguard
      exact (this.mono hcn).mono_budget hKn
    · have hτ : |u - s| ≤ eulerTiltCommonRadius (1 / 32) / (16 * d1) := by
        rw [abs_of_nonneg (by linarith)]
        linarith [hu.2]
      have hexpmono : Real.exp (u - s) - 1 ≤ Real.exp (directCoarseStartup (N + 1) h) - 1 := by
        have := Real.exp_le_exp.2 (show u - s ≤ directCoarseStartup (N + 1) h by linarith [hu.2])
        linarith
      have hΔ' : ‖(Real.exp (u - s) - 1) • (mhat - Channel.posteriorMean prior s z)‖ ≤
          eulerTiltCommonRadius (1 / 32) / Real.sqrt (16 * d1) := by
        have hexp1 : 0 ≤ Real.exp (u - s) - 1 := by
          have := Real.one_le_exp (show 0 ≤ u - s by linarith)
          linarith
        rw [norm_smul, Real.norm_of_nonneg hexp1]
        calc (Real.exp (u - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
            ≤ (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec :=
              mul_le_mul hexpmono hcache (norm_nonneg _) (by
                have := Real.one_le_exp (show 0 ≤ directCoarseStartup (N + 1) h by
                  have := directCoarseStartup_pos (N + 1) hh; linarith)
                linarith)
          _ ≤ _ := hΔ
      have := directComputed_euler_covariance_le (prior := prior) (J := N + 1) (by omega) hh h3 (by linarith) hρpos hst
        hth hT0 hcache hguard (by linarith) hτ hΔ' hT0.exp_start
      calc _ ≤ 4 * (158 * (12 * L)) := this
        _ = 632 * (12 * L) := by ring


/-- **The anchor accuracy at the Euler quadrature points is derived** (no exceptional event): from the starting event `(1/32, 16 d₁)`, the cache error
`E_c`, `3h ≤ 1/65` and `(e^{3h} - 1) E_c ≤ 1`, the anchor `v_j m̂_s^cache` of the probes at the quadrature point `j` is within
`385 √(17 d₁) + 2 E_c ≤ R` of the exact posterior mean `m_{u_j}(z_j)` (`startMoment_at_computed_point`, `lem:forward-posterior-moments`). -/
theorem dirKL_anc_euler (P : DirApproxParams) (s h : ℝ) (z cache : EuclideanSpace ℝ ι) {d1 Ec R : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ 1 / 65) (hsmall : (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hR : 385 * Real.sqrt (17 * d1) + 2 * Ec ≤ R) (j : Fin (P.J + 2)) :
    ‖dirApproxV3KLCenter P h cache j -
      Channel.posteriorMean prior (dirApproxV3KLTime P s h j) (dirApproxV3KLPoint P h z cache j)‖ ≤ R := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv1 : 1 ≤ dirApproxV3KLScale P h j := Tests.one_le_approxKLScale hvp P.J j
  have hv2 : dirApproxV3KLScale P h j ≤ Real.exp (3 * h) := Tests.approxKLScale_le hvp P.J j
  have hτ0 : 0 ≤ Real.log (dirApproxV3KLScale P h j) := Real.log_nonneg hv1
  have hτh : Real.log (dirApproxV3KLScale P h j) ≤ 3 * h := by
    calc Real.log (dirApproxV3KLScale P h j) ≤ Real.log (Real.exp (3 * h)) :=
          Real.log_le_log (by linarith) hv2
      _ = 3 * h := Real.log_exp _
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hexp : Real.exp (Real.log (dirApproxV3KLScale P h j)) = dirApproxV3KLScale P h j :=
    Real.exp_log (by linarith)
  have hsm : (Real.exp (Real.log (dirApproxV3KLScale P h j)) - 1) * Ec + ‖(0 : EuclideanSpace ℝ ι)‖ ≤ 1 := by
    rw [hexp, norm_zero, add_zero]
    have : dirApproxV3KLScale P h j - 1 ≤ Real.exp (3 * h) - 1 := by linarith
    nlinarith
  have hm := startMoment_at_computed_point prior s (Real.log (dirApproxV3KLScale P h j)) h z (0 : EuclideanSpace ℝ ι)
    cache hd1 hstart hτ0 hτh h3 hcache (le_refl _) hsm
  have e : z + (Real.exp (Real.log (dirApproxV3KLScale P h j)) - 1) • cache + (0 : EuclideanSpace ℝ ι) =
      dirApproxV3KLPoint P h z cache j := by
    rw [hexp]; simp [dirApproxV3KLPoint, Tests.approxKLPoint, dirApproxV3KLScale]
  have e2 : s + Real.log (dirApproxV3KLScale P h j) = dirApproxV3KLTime P s h j := rfl
  rw [e, e2, hexp] at hm
  have := hm.2
  rw [norm_sub_rev]
  exact this.trans hR

end Startup

section Cert

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)

include p in
/-- **Posterior bounds along the iterate `Z^{[k]}` at the real times of the panels** (`lem:propagation`(b)): for every `k ≤ K` and every
time `t` of every panel, the exponential moment bound `(c, K_n)` (`c ≤ 1/2880`) and `‖C_t(Z^{[k]}(t))‖_F ≤ 632·12 L_h`. -/
theorem dirKL_panel_cert (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (Ec εn : ℝ) (K : ℕ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hr : DirKLRoundsOut prior hN b d1 h L Cstar cρ s Ec εn K z mhat F prev) (hεn : 0 ≤ εn)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {c Kn : ℝ} (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ Kn) :
    ∀ k ≤ K, ∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i,
      PosteriorExpMoment prior t (prev k t) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t (prev k t))) ≤ 632 * (12 * L) := by
  have hh : 0 < h := p.step_pos
  have hT := hr.1
  have hdata := hr.2.2
  intro k hk i t ht
  have hB0 : 0 ≤ dirWireDataBound N b L Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L))
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
    linarith
  have hprevk := dirProp_prev_eq_hull hN hh z mhat F prev hprev0 hprevS k i ht
  have hdataB : ∀ j, k = j + 1 → ∀ q' j' : Fin (N + 1),
      ‖dirResData hN s h mhat (F j) (prev j) q' j'‖ ≤ dirWireDataBound N b L Ec εn := by
    intro j hj q' j'
    exact hdata j (by omega) q' j'
  have hdisp := dirWire_hull_displacement_le hN hh z mhat F prev hB0 k hdataB i ht
  have hmom := dirWire_node_moment prior p hC hc0 hc1 (hT k hk) hcache hEc i ht hdisp hcn hKn
  rw [hprevk]
  exact hmom

include p in
/-- **The certificate along the iterates at every real time** (`hcert` of `dirDom_coarse_displacement`): on the panels from
`dirKL_panel_cert`, on the startup interval from the hypothesis `hstartup` (proved by `dirKL_startup_cert`). -/
theorem dirKL_cert_all (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (Ec εn : ℝ) (K : ℕ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hr : DirKLRoundsOut prior hN b d1 h L Cstar cρ s Ec εn K z mhat F prev) (hεn : 0 ≤ εn)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {c Kn : ℝ} (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ Kn)
    (hstartup : ∀ k ≤ K, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (prev k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (prev k u))) ≤ 632 * (12 * L)) :
    ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (prev k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (prev k u))) ≤ 632 * (12 * L) := by
  have hh : 0 < h := p.step_pos
  have hpanel := dirKL_panel_cert prior hN p hC hc0 hc1 Ec εn K z mhat F prev hprev0 hprevS hr hεn hcache hEc hcn hKn
  intro k hk u hu
  by_cases hus : u ≤ s + directCoarseStartup (N + 1) h
  · exact hstartup k hk u ⟨hu.1, hus⟩
  · have hu' : u ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := by
      rw [iUnion_directCoarsePanel (by omega : 2 ≤ N + 1) s hh]
      exact ⟨le_of_not_ge hus, hu.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu'
    exact hpanel k hk i u hi

include p in
/-- **The computed iterates are close to the exact-score iterates, and `hLip` holds** (`lem:propagation`(a), the ordered induction
resolving `hLip`): for every `k ≤ K` and every `u ∈ [s, s+h]`, `‖Z^{[k]}(u) - Z^{[k],⋆}(u)‖ ≤ (56/3) h ε_n` and `m_u` is
`3 max(1, 632·12 L_h)`-Lipschitz between them.  The inputs are the induction output `DirKLRoundsOut`, the certificate on the startup interval
(`dirKL_startup_cert`) and the `lem:shift` guards at `D = (56/3) h ε_n`. -/
theorem dirKL_displacement (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (Ec εn : ℝ) (hεn : 0 ≤ εn) (hEcn : Ec ≤ εn) (hh2 : h ≤ 1 / 2)
    (K : ℕ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hr : DirKLRoundsOut prior hN b d1 h L Cstar cρ s Ec εn K z mhat F prev)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {c Kn R' : ℝ} (hc : 0 < c) (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ Kn)
    (hstartup : ∀ k ≤ K, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (prev k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (prev k u))) ≤ 632 * (12 * L))
    (hK1 : 1 ≤ Kn) (hR : 0 ≤ R') (hKR : Kn ≤ R' ^ 2)
    (hradius : Kn + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * εn) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 (632 * (12 * L))) ≤ 1 / 4) :
    (∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖prev k u - directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) k u‖ ≤ 56 / 3 * h * εn) ∧
    (∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (prev k u) -
          Channel.posteriorMean prior u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z
            (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u)‖ ≤
        3 * max 1 (632 * (12 * L)) *
          ‖prev k u - directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖) := by
  have hh : 0 < h := p.step_pos
  have hJ : 2 ≤ N + 1 := by omega
  have hcert := dirKL_cert_all prior hN p hC hc0 hc1 Ec εn K z mhat F prev hprev0 hprevS hr hεn hcache hEc hcn hKn
    hstartup
  have hprev : ∀ k, prev k = dirApproxRowsCurve hJ s h z mhat F k := by
    intro k
    induction k with
    | zero => rw [hprev0]; rfl
    | succ k ih => rw [hprevS k, dirApproxRowsCurve_succ, ih]
  have hpic : ∀ k, dirApproxCoarsePicard hJ s h z mhat F k = prev k := by
    intro k
    rw [dirApproxCoarsePicard_eq_rowsCurve, hprev k]
  have hcert' : ∀ k < K, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirApproxCoarsePicard hJ s h z mhat F k u))) ≤
        632 * (12 * L) := by
    intro k hk u hu
    rw [hpic k]
    exact hcert k hk.le u hu
  have hest' : ∀ k < K, ∀ i j : Fin (N + 1),
      ‖F k (directCoarseNode hJ s h (i, j)) (dirApproxCoarsePicard hJ s h z mhat F k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F k (directCoarseNode hJ s h (i, j)))‖ ≤ εn := by
    intro k hk i j
    rw [hpic k]
    exact hr.2.1 k hk i j
  have hm : ‖mhat - Channel.posteriorMean prior s z‖ ≤ εn := hcache.trans hEcn
  have hdisp := dirDom_coarse_displacement prior hN hJ s hh z mhat F hεn hh2 hm K hest' hcert' hc hK1 hR hKR hradius
    hD hDq hκ
  refine ⟨fun k hk u hu => ?_, fun k hk u hu => ?_⟩
  · rw [← hpic k]; exact hdisp.1 k hk u hu
  · rw [← hpic k]
    rcases hk.lt_or_eq with hk' | rfl
    · exact hdisp.2 k hk' u hu
    · have hex : PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F k u) c Kn ∧
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirApproxCoarsePicard hJ s h z mhat F k u))) ≤
            632 * (12 * L) := by
        rw [hpic k]
        exact hcert k le_rfl u hu
      have := dirDom_lipschitz_of_cert prior u c Kn R' (632 * (12 * L)) (56 / 3 * h * εn)
        (dirApproxCoarsePicard hJ s h z mhat F k u)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u)
        hc hK1 hR hKR hradius hD hDq hex.1 hex.2
        (by have := hdisp.1 k le_rfl u hu; rwa [norm_sub_rev] at this)
      rw [norm_sub_rev, norm_sub_rev (dirApproxCoarsePicard hJ s h z mhat F k u)]
      exact this

end Cert

end SqrtDiffusion.Algorithm.DirectApprox
