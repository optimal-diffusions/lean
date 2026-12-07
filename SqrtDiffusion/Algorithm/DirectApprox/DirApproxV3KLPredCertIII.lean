import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertFinal

/-!
# `prop:predictor-certificate` (iii): completeness under the exact-score comparison hypotheses of the manuscript

`docs/implementation/T5-v3-predcert.md`.

* `DirApproxSchedData.hsum_of_eps_residual`: the residual margin `hsum` from the exact-score residual `r ≤ ε_h/(2 C_est log J_val)` (`eq:completeness-hypotheses`; the existing
  `hsum_of_prefactor'` needs the much smaller `prefactor J³ √d₁/(26/25)^J`);
* `dirKLAsm_completeness_exp_eps`, `dirKLAsm_completeness_of_exact_derived_eps`: the completeness transfer with this residual hypothesis;
* `dirKLPred_completeness`: item (iii) for the schedule, with `θ c = κ/8000`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Predictor

/-- **`hsum` of `dirRes_coarse_accepts_of_exact` from the manuscript's residual hypothesis `r ≤ ε_h/(C log J_val)`**, `C = 2 C_est`: with `N + 1 = J`, `N_val + 1 = J_val`, the estimate
error `ε_e = K_est E_h`, a Lipschitz constant with `h L ≤ 1/1000`,
`r + (e^h ε_e + Λ_I((1+e^h) ε_e + L D*)) + L D* ≤ ε_h/(C_est log J_val)`. -/
theorem DirApproxSchedData.hsum_of_eps_residual (S : DirApproxSchedData) {N Nv : ℕ} (hN : N + 1 = S.J)
    (hNv : Nv + 1 = S.Jval) {h L r : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) (hL0 : 0 ≤ L)
    (hhL : h * L ≤ 1 / 1000)
    (hr : r ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ))) :
    r + (Real.exp h * S.epsN h + lebesgueLog N * ((1 + Real.exp h) * S.epsN h + L *
          (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)) ≤
      S.eps h / (S.A.Cest * Real.log ((Nv : ℝ) + 1)) := by
  have hN' : N = S.J - 1 := by omega
  have hNv' : ((Nv : ℝ) + 1) = (S.Jval : ℝ) := by exact_mod_cast hNv
  rw [hN', hNv']
  have h2 := S.rest_margin' hh hhi hL0 hhL
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have e : S.eps h / (S.A.Cest * Real.log (S.Jval : ℝ)) =
      S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) +
        S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
    field_simp; ring
  rw [e]
  linarith

end SqrtDiffusion.Parameters

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Exp

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **Item (iii) with the residual hypothesis of the manuscript** (`eq:completeness-hypotheses`): `dirKLAsm_completeness_exp` with the exact-score residual `r ≤ ε_h/(C log J_val)`,
`C = 2 C_est` (instead of the unweakened prefactor `J³ √d₁/(26/25)^J`). -/
theorem dirKLAsm_completeness_exp_eps (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s q.1)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    (hAE : ∀ l : Fin ((schedParams S h).J + 1),
      Tests.approxMomTarget prior s (dirApproxV3KLScale (schedParams S h) h l.succ) (dirApproxV3Cache score s q.1)
        (dirApproxV3KLPoint (schedParams S h) h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    (hAA : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1)
        (dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp) ≤ (schedParams S h).κmom * (schedParams S h).L / 20)
    (hKLc : Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0') {r : ℝ}
    (hr : r ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hcomp : ∀ σ, q ∈ dirKLCompSet prior (schedParams S h) (schedParams_two_le_J S h) s h score σ := by
    intro σ
    cases σ with
    | cache => exact mem_univ _
    | startCov => exact hCS
    | eulerCov l => exact hAE l
    | node kk i j => exact mem_univ _
    | auxCov kk pp => exact hAA kk pp
    | validation i j => exact mem_univ _
  have hall := dirKL_all_decisions prior q hgood hrej hrejKL hcomp hKLc
  have hrounds := dirKLAsm_rounds_sched_exp S prior μ s score A hlo hhi q hgood hall
  have hcert := dirKLAsm_certificates_sched_exp S prior μ s score hB A hlo hhi q hgood hall
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
  obtain ⟨hEc, -, -⟩ := S.margins hlo hhi
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hL0 : 0 ≤ 3 * max 1 (632 * (12 * S.tol h)) := by positivity
  have hLle : 3 * max 1 (632 * (12 * S.tol h)) ≤ 23000 * S.tol h := by
    have ht1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have : max 1 (632 * (12 * S.tol h)) = 632 * (12 * S.tol h) := max_eq_right (by linarith)
    rw [this]; linarith
  have hhL := S.h_mul_L_le_small' hh hLle
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hCL : 1 ≤ S.A.CL * Real.log (((schedParams S h).Nval : ℝ) + 1) := by
    rw [hNvcast]; exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  have hest : S.epsN h ≤ S.eps h / (S.A.Cest * Real.log (((schedParams S h).Nval : ℝ) + 1)) := by
    rw [hNvcast]; exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  have hsum := S.hsum_of_eps_residual (N := S.J - 1) (Nv := (schedParams S h).Nval)
    (by have h2 : 2 ≤ S.J := S.sched.common.two_le_J; omega)
    (by have h2 : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval; show S.Jval - 1 + 1 = S.Jval; omega) hh hhi hL0 hhL hr
  have hres := SqrtDiffusion.RhoJ.ExpG.dirKL_residualDecision_of_good prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ rfl score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl
    (S.epsN_nonneg h) A.hNJ q hgood hall hrounds (hcert.2.1.trans (S.Ec_le_epsN hB.Kest_ge hhi)) hcert.2.1 hEc' A.hκv
    A.hcv0 A.hcv A.hKv A.hεv hL0 hcert.2.2.2.2 (by linarith) hh hexact (S.sched.epsilon_pos h) hCL S.A.Cest_ge hest hsum
  rw [dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) (S.prec_pos h)]
  exact ⟨hall, hres⟩



/-- **`dirKLAsm_completeness_exp_of_exact_derived_mult` with the manuscript's residual hypothesis** `r' ≤ ε_h/(2 C_est log J_val)`. -/
theorem dirKLAsm_completeness_of_exact_derived_eps (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hxe : ∀ kk pp, X.xe kk pp = dirKLExactAux S prior s h q.1 kk pp)
    (hδa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ X.δa)
    {r' : ℝ} (hr : r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hcomp, hKLg⟩ := X.comp prior
    (fun kk pp hbef => by
      rw [hxe]
      exact (dirKLAsm_auxDisp_sched_exp S prior μ s score hB A hlo hhi q hgood kk pp hbef).trans hδa)
    hh (schedEc_nonneg S hhi A.hEcK) A.hkl.hκ A.hkl.hK0 A.hkl.h3κ hgood hrej hrejKL
  exact dirKLAsm_completeness_exp_eps S prior μ s score hB A hlo hhi q hgood hrej hrejKL (hcomp .startCov)
    (fun l => hcomp (.eulerCov l)) (fun kk pp => hcomp (.auxCov kk pp)) hKLg hr hexact

end Exp

section Comp

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)

/-- The starting slot is reached at every history: the only earlier slot is the cache, which always accepts. -/
theorem dirKLPred_reach_start (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)) :
    q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score .startCov := by
  intro τ hτ
  cases τ with
  | cache => exact (rfl : dirApproxV3KLDecision (schedParams S h) (schedParams_two_le_J S h) s h score q.1
      (dirApproxV3KLToSeeds q.2) .cache = true)
  | startCov => exact absurd hτ (lt_irrefl _)
  | eulerCov l => exact absurd hτ (by simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex])
  | node kk i j => exact absurd hτ (by simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex])
  | auxCov kk p => exact absurd hτ (by simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex])
  | validation i j => exact absurd hτ (by simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex])

include G hlo hhi hprior hscore hass hu

/-- **`prop:predictor-certificate` (iii): completeness before the first exception.**  For a history before the first exception (`dirKLPredGood`, outside the false rejection events of the second
moment tests and of the forward KL test) such that the exact-score comparison has
* starting covariance `|C_s(z)|_F ≤ θ c L_h`,
* forward KL from the starting posterior to the Euler look-ahead posterior at most `θ c/𝔏₂`,
* second moment `|E_{ν_{u,x}}[(e^s X_0 - m_s(z))(e^s X_0 - m_s(z))ᵀ]|_F ≤ θ c L_h` at the Euler look-ahead point and at every auxiliary point,

with `θ c = κ/8000`, and the exact-score nodal residual of the final candidate is at most `ε_h/(C log J_val)`, `C = 2 C_est` (`eq:completeness-hypotheses`), the coarse step accepts: every test
accepts.  The exact auxiliary points are assumed to lie within `r ≤ √𝔡₁` of the Euler look-ahead point (`hr`, `hauxD`; derived in the manuscript from the exact-score trajectory
neighborhood lemma, not wired here). -/
theorem dirKLPred_completeness (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hgood : q ∈ dirKLPredGood S h prior score s)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta) (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2)))
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ S.X.κ * S.tol h / 8000)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ S.X.κ * S.tol h / 8000)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ S.X.κ / (8000 * S.L2))
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ S.X.κ * S.tol h / 8000)
    {r : ℝ} (hr : r ^ 2 ≤ S.d1)
    (hauxD : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      ‖dirKLExactAux S prior s h q.1 kk pp -
        Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r)
    {r' : ℝ} (hr' : r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h i,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K t)‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  let A0 := dirKLPredInputs0 G hlo hhi prior hprior score hscore s umax εsc hass hu
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
    (hgood .startCov (dirKLPred_reach_start score s q)).1.1.1
  have hL2 := S.L2_pos
  have hκ0 := S.X.κ_pos
  have hκ1 := S.X.κ_le
  have hBx0 : 1 / S.L2 ^ 3 ≤ S.X.κ * S.tol h / 8000 := by
    have h1 := kappa_tol_ge G hlo hhi
    have h2 : 1 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := L2_huge S
      nlinarith [pow_pos hL2 2]
    linarith
  have hε0 : 0 ≤ S.X.κ / (8000 * S.L2) := by positivity
  have hε1 : S.X.κ / (8000 * S.L2) ≤ 1 / (100 * S.L2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact dirKLAsm_completeness_of_exact_derived_eps S prior 0 s score G.compBounds A0 hlo hhi q hgood hrej hrejKL
    (exactCompSched G hlo hhi prior s score q hBx0 le_rfl hε0 hε1 hr hmS hstartX hlookX hKLX hauxX hauxD)
    (fun _ _ => rfl) (le_of_eq rfl) hr' hexact

end Comp

end SqrtDiffusion.Algorithm.DirectApprox
