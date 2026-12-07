import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSched

/-!
# Completeness (iii): the Lipschitz constant of the end-to-end chain (adapter)

`dirApprox_completeness_sched` (`DirApproxCompSched.lean`) assumes the Lipschitz constant `L` between the computed and the
exact-score iterates to satisfy `L <= 8000 L_h`.  The chain of the end-to-end assembly produces
`L = 3 max(1, 632 * 12 L_h) = 22752 L_h` (`lem:shift`(a) transfers the covariance bound `632 * 12 L_h` of the hull at the real
points of the computed iterate with the factor `3`; `DirApproxDomLip`).  The only place where the constant `8000` enters the
completeness numerics is `h L <= 1/1000` (`DirApproxSchedData.h_mul_L_le_small`).  This file restates `rest_margin`,
`hsum_of_prefactor`, `schedResidualCompHyp` and `dirApprox_completeness_sched` with the hypothesis `h L <= 1/1000` in place
of `L <= 8000 L_h` (proofs copied verbatim, with this single change), and proves that `L <= 23000 L_h` gives
`h L <= 1/1000` (`h_mul_L_le_small'`).  Nothing existing is changed.
-/

set_option maxHeartbeats 1600000
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Predictor Algorithm.Execution

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `h L ≤ 1/1000` for `L ≤ 23000 L_h` (the end-to-end chain gives `L = 22752 L_h`). -/
theorem h_mul_L_le_small' {h L : ℝ} (hh : 0 < h) (hL : L ≤ 23000 * S.tol h) : h * L ≤ 1 / 1000 := by
  have h1 := S.sched.step_mul_tolerance_le hh
  have h2 := S.inv_L2_pow4_le
  have hm : h * L ≤ h * (23000 * S.tol h) := mul_le_mul_of_nonneg_left hL hh.le
  have e : h * (23000 * S.tol h) = 23000 * (h * S.tol h) := by ring
  have h3 : 23000 * (h * S.tol h) ≤ 23000 * (1 / S.L2 ^ 4) := by
    have : h * S.tol h ≤ 1 / S.L2 ^ 4 := h1
    linarith
  have h4 : 23000 * (1 / S.L2 ^ 4) ≤ 23000 * (1 / (147460 : ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h5 : 23000 * (1 / (147460 : ℝ) ^ 4) ≤ 1 / 1000 := by norm_num
  linarith

/-- **The remaining terms of `hsum`**, for any Lipschitz constant with `h L ≤ 1/1000`, are at most `ε_h/(2 C_est log J_val)`. -/
theorem rest_margin' {h L : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) (hL0 : 0 ≤ L) (hhL : h * L ≤ 1 / 1000) :
    Real.exp h * S.epsN h + lebesgueLog (S.J - 1) * ((1 + Real.exp h) * S.epsN h + L *
        (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L))) +
      L * (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)) ≤
    S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)) := by
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  have hε := S.sched.epsilon_pos h
  have hεn0 := S.epsN_nonneg h
  have hhL' := hhL
  have hΛ6 := S.six_le_lebesgueLog_J
  have hΛ16 := S.lebesgueLog_J_le
  have hh1 : h ≤ 1 := hhi.trans S.hC_le_one
  have hexp1 := exp_sub_one_le_three_mul hh.le hh1
  have he3 : Real.exp h ≤ 3 := by
    have := Real.exp_le_exp.2 hh1
    linarith [Real.exp_one_lt_d9]
  have hexp0 : 1 ≤ Real.exp h := Real.one_le_exp hh.le
  have hden : (1 : ℝ) / 2 ≤ 1 - 4 * h * L := by nlinarith
  have hden0 : 0 < 1 - 4 * h * L := by linarith
  set εe := S.epsN h with hεe
  set Dst := ((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L) with hDst
  have hnum : (Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe ≤ 19 * h * εe := by
    have h1 : (Real.exp h - 1) * εe ≤ 3 * h * εe := mul_le_mul_of_nonneg_right hexp1 hεn0
    have h2 : 4 * h * (1 + Real.exp h) * εe ≤ 16 * h * εe := by
      have : 4 * h * (1 + Real.exp h) ≤ 16 * h := by nlinarith
      exact mul_le_mul_of_nonneg_right this hεn0
    linarith
  have hnum0 : 0 ≤ (Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe := by
    have : 0 ≤ (Real.exp h - 1) * εe := mul_nonneg (by linarith) hεn0
    have : 0 ≤ 4 * h * (1 + Real.exp h) * εe := by positivity
    linarith
  have hD : Dst ≤ 38 * h * εe := by
    rw [hDst, div_le_iff₀ hden0]
    have : 38 * h * εe * (1 - 4 * h * L) ≥ 38 * h * εe * (1 / 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    nlinarith
  have hD0 : 0 ≤ Dst := div_nonneg hnum0 hden0.le
  have hLD : L * Dst ≤ εe := by
    have h1 : L * Dst ≤ L * (38 * h * εe) := mul_le_mul_of_nonneg_left hD hL0
    have h2 : L * (38 * h * εe) = 38 * (h * L) * εe := by ring
    have h3 : 38 * (h * L) * εe ≤ 38 * (1 / 1000) * εe :=
      mul_le_mul_of_nonneg_right (by linarith) hεn0
    nlinarith
  have hLD0 : 0 ≤ L * Dst := mul_nonneg hL0 hD0
  set Λ := lebesgueLog (S.J - 1) with hΛ
  have hsum : Real.exp h * εe + Λ * ((1 + Real.exp h) * εe + L * Dst) + L * Dst ≤ 6 * Λ * εe := by
    have h1 : Real.exp h * εe ≤ 3 * εe := mul_le_mul_of_nonneg_right he3 hεn0
    have h2 : (1 + Real.exp h) * εe + L * Dst ≤ 5 * εe := by
      have : (1 + Real.exp h) * εe ≤ 4 * εe := mul_le_mul_of_nonneg_right (by linarith) hεn0
      linarith
    have h3 : Λ * ((1 + Real.exp h) * εe + L * Dst) ≤ Λ * (5 * εe) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 4 * εe ≤ Λ * εe := mul_le_mul_of_nonneg_right (by linarith) hεn0
    nlinarith
  -- εe ≤ K_est ε/𝔏₂
  have hE := S.sched.retainedCal_E_le h
  have hεe' : εe ≤ S.A.Kest * (S.eps h / S.L2) := by
    rw [hεe]; unfold DirApproxSchedData.epsN
    exact mul_le_mul_of_nonneg_left hE S.A.Kest_nonneg
  have hL2 := S.L2_pos
  have hℓ2 := S.log_Jval_le
  have hKC := S.Kest_Cest_C0_le
  have hC0L := S.C0_le_L1
  have hC0 := S.c.one_le_C0
  have hL1 := S.L1_ge
  have hpow : S.L1 ^ 5 ≤ S.L2 := by
    have h8 := S.L1_pow_eight_le_L2
    have : S.L1 ^ 5 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  refine hsum.trans ?_
  rw [le_div_iff₀ (by positivity)]
  -- 6 Λ εe · (2 Cest ℓ) ≤ ε
  have hK0 := S.A.Kest_nonneg
  have step1 : 6 * Λ * εe ≤ 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) := by
    have : 6 * Λ ≤ 96 * (S.c.C0 * S.L1) := by linarith
    exact mul_le_mul this hεe' hεn0 (by positivity)
  have step2 : 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * Real.log (S.Jval : ℝ)) ≤
      96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * (2 * (S.c.C0 * S.L1 ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
  have step3 : 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * (2 * (S.c.C0 * S.L1 ^ 2))) =
      S.eps h * (384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 / S.L2) := by
    field_simp; ring
  have step4 : 384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 ≤ S.L2 := by
    have h1 : 384 * (S.A.Kest * S.A.Cest * S.c.C0) * S.c.C0 * S.L1 ^ 3 ≤
        384 * (S.L1 / 8) * (S.L1 / 64) * S.L1 ^ 3 := by
      have hA0 : 0 ≤ S.A.Kest * S.A.Cest * S.c.C0 := by positivity
      apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKC (by norm_num)) hC0L (by linarith)
        (by positivity)) le_rfl (by positivity) (by positivity)
    have h2 : 384 * (S.L1 / 8) * (S.L1 / 64) * S.L1 ^ 3 = (3 / 4) * S.L1 ^ 5 := by ring
    have h3 : (0 : ℝ) ≤ S.L1 ^ 5 := by positivity
    linarith
  calc 6 * Λ * εe * (2 * S.A.Cest * Real.log (S.Jval : ℝ))
      ≤ 96 * (S.c.C0 * S.L1) * (S.A.Kest * (S.eps h / S.L2)) * (2 * S.A.Cest * Real.log (S.Jval : ℝ)) :=
        mul_le_mul_of_nonneg_right step1 (by positivity)
    _ ≤ _ := step2
    _ = _ := step3
    _ ≤ S.eps h * 1 := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        rw [div_le_one hL2]; exact step4
    _ = S.eps h := mul_one _


/-- **`hsum` of `dirRes_coarse_accepts_of_exact`.**  With `N + 1 = J`, `N_val + 1 = J_val`, the estimate error
`ε_e = K_est E_h` (`S.epsN h`), a Lipschitz constant `L ≤ 8000 L_h` (so `4 h L < 1`), and an exact-score residual `r`
at most the unweakened `prefactor J³ √d₁/(26/25)^J`:
`r + (e^h ε_e + Λ_I((1+e^h) ε_e + L D*)) + L D* ≤ ε_h/(C_est log J_val)`. -/
theorem hsum_of_prefactor' (hB : DirApproxCompBounds S.A) {N Nv : ℕ} (hN : N + 1 = S.J)
    (hNv : Nv + 1 = S.Jval) {h L r : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) (hL0 : 0 ≤ L)
    (hhL : h * L ≤ 1 / 1000)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J) :
    r + (Real.exp h * S.epsN h + lebesgueLog N * ((1 + Real.exp h) * S.epsN h + L *
          (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * S.epsN h + 4 * h * (1 + Real.exp h) * S.epsN h) / (1 - 4 * h * L)) ≤
      S.eps h / (S.A.Cest * Real.log ((Nv : ℝ) + 1)) := by
  have hN' : N = S.J - 1 := by omega
  have hNv' : ((Nv : ℝ) + 1) = (S.Jval : ℝ) := by exact_mod_cast hNv
  rw [hN', hNv']
  have h1 := S.panel_residual_margin hB hh hhi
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


end DirApproxSchedData
end SqrtDiffusion.Parameters


set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Tests
open SqrtDiffusion.Predictor DirApproxSchedData

section Residual
variable (S : DirApproxSchedData) (hB : DirApproxCompBounds S.A)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

include hB in
/-- **All numerical fields of `DirApproxResidualCompHyp` under `eq:schedule`.**  Inputs (analytic, from the
induction of `lem:propagation` and the prescribed score error): the cache error, the per-round nodal estimate
errors, the Lipschitz bound, the exact-score residual `r` (see `schedComp_hexact`), the validation estimate
errors.  `ε_e = ε_est = K_est E_h`, `L ≤ 8000 L_h`, `r` at most the unweakened prefactor bound. -/
theorem schedResidualCompHyp' {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC)
    (s : ℝ) (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (z : EuclideanSpace ℝ (Fin S.data.d)) (sd : DirApproxCoarseSeeds (schedParams S h) (Fin S.data.d))
    (K : ℕ) (hKJ : S.J = K + 1) {L r : ℝ} (hL0 : 0 ≤ L) (hhL : h * L ≤ 1 / 1000)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hm : ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤
      S.epsN h)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (schedParams S h).J,
      ‖dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds k
          (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j)))‖ ≤ S.epsN h)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u -
          directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hexact : ∀ q : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h q,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1)) d
        (directCoarsePanel (schedParams S h).J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse (schedParams S h).a
          (dirApproxValNode (schedParams_Nval_pos S h) s h)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1))) score sd.residual i j -
        Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1)) i j)‖ ≤ S.epsN h) :
    DirApproxResidualCompHyp prior (schedParams S h) (schedParams_two_le_J S h)
      (schedParams_Nval_pos S h) s h score z sd K L (S.epsN h) r S.A.CL S.A.Cest (S.epsN h) := by
  have hJval : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval
  have hJp : 0 < S.J := S.sched.common.J_pos
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hℓ := S.one_le_log_Jval
  have hCest := S.A.Cest_pos
  refine
    { hK := by show S.J = K + 1; exact hKJ
      hκres := rfl
      hL := hL0
      hεe := S.epsN_nonneg h
      hm := hm
      hestn := hestn
      hLip := hLip
      hκ := ?_
      hexact := hexact
      hε := S.sched.epsilon_pos h
      hCL := ?_
      hCest := S.A.Cest_ge
      hest := ?_
      hsum := ?_
      hmval := hmval }
  · linarith
  · rw [hNvcast]
    exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  · rw [hNvcast]
    exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  · have := S.hsum_of_prefactor' hB (N := S.J - 1) (Nv := (schedParams S h).Nval) (by omega) (by show S.Jval - 1 + 1 = S.Jval; omega) hh hhi hL0 hhL hr
    exact this

end Residual

section Final
variable (S : DirApproxSchedData) (hB : DirApproxCompBounds S.A)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

include hB in
/-- **Completeness (iii) of `prop:predictor-certificate` for the direct coarse step under `eq:schedule`
(deterministic part).**  For a coarse step size `h_f ≤ h ≤ h_c` (so `P = schedParams S h`), the actual coarse step is
accepted, from

* the completeness bounds at the computed nominal points of the executed tests (`hCS`, `hAE`, `hAA`; for the
  Euler point `dirComp_euler_target_le` + `DirApproxSchedData.euler_margin` turn the manuscript's
  covariance/mean displacement hypotheses at the exact Euler point into `hAE`),
* the mixed-time Jeffreys divergence at the computed Euler point `≤ 2 θ c/𝔏₂` with `2 θ c ≤ 1/8`
  (`dirComp_mixed_jeffreys_le` produces it from the exact-score divergence and the variance hypothesis),
* the draws lying outside the exceptional sets and satisfying the prescribed score error side conditions
  (probabilistic inputs, masses `dirPropMomBad_measure_le`, `dirPropMixedBad_measure_le`),
* the residual stage (`DirApproxResidualCompHyp` through `schedResidualCompHyp`: numerical fields proved).

The margins `hmarginM`, `hsum`, `hε`, `hCL`, `hCest`, `hest`, `hκ` of the proof are not hypotheses: they are
`mixed_margin`, `hsum_of_prefactor`, ... under `DirApproxCompBounds S.A` and `1 ≤ κ_mix`. -/
theorem dirApprox_completeness_sched' (hκmix : 1 ≤ S.X.κmix) {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (z : EuclideanSpace ℝ (Fin S.data.d)) (sd : DirApproxCoarseSeeds (schedParams S h) (Fin S.data.d))
    -- the starting test
    (hlocS : PosteriorExpMoment prior s z (1 / 32) (schedPropConsts S h).K)
    (hsideS : DirPropMomScore prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) s z sd.startCov)
    (hgoodS : sd.startCov ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) s z ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    -- the Euler look-ahead test
    (hlocE : PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) (1 / 32) (schedPropConsts S h).K)
    (hsideE : DirPropMomScore prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) sd.eulerCov)
    (hgoodE : sd.eulerCov ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
      (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h))
      (dirApproxVCache (schedParams S h) s score z sd)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd) ≤
        (schedParams S h).κmom * (schedParams S h).L / 20)
    -- the mixed-time test
    (θc : ℝ) (hθc : 2 * θc ≤ 1 / 8)
    (hgoodM : sd.mixed ∉ dirPropMixedBad prior s h (P := schedParams S h) (k := schedMixedConsts S h) z
      (dirApproxVCache (schedParams S h) s score z sd))
    (hscoreM : |approximateMixedTimeStatistic (Oracle.normalizedField score) s z
        (dirApproxVCache (schedParams S h) s score z sd) (Real.exp (3 * h)) (schedParams S h).a sd.mixed -
      exactMixedTimeStatistic prior s z (dirApproxVCache (schedParams S h) s score z sd) (Real.exp (3 * h))
        (schedParams S h).a sd.mixed| ≤ (schedMixedConsts S h).ηmix)
    (hjcM : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint (schedParams S h) s h score z sd))).toReal ≤ 2 * θc / S.L2)
    -- the auxiliary points of every round
    (hlocA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      PosteriorExpMoment prior (s + 3 * h)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p) (1 / 32)
        (schedPropConsts S h).K)
    (hsideA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      DirPropMomScore prior (schedParams S h) (schedPropConsts S h) (Oracle.normalizedField score)
        (s + 3 * h) (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p)
        (sd.auxCov k p))
    (hgoodA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      sd.auxCov k p ∉ dirPropMomBad prior (schedParams S h) (schedPropConsts S h)
        (Oracle.normalizedField score) (s + 3 * h)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p)
        ⟨0, (SchedGuards.momGuards S hhi).hJ⟩)
    (hAA : ∀ k, k < (schedParams S h).K → ∀ p : HullIndex (schedParams S h).J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache (schedParams S h) s score z sd)
        (dirApproxVAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score z sd k p) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    -- the residual stage
    (K : ℕ) (hKJ : S.J = K + 1) {L r : ℝ} (hL0 : 0 ≤ L) (hhL : h * L ≤ 1 / 1000)
    (hr : r ≤ directCoarseResidualPrefactor * (S.J : ℝ) ^ 3 * Real.sqrt S.d1 / (26 / 25 : ℝ) ^ S.J)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (schedParams S h).J,
      ‖dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds k
          (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode (schedParams_two_le_J S h) s h (i, j))
          (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k
            (directCoarseNode (schedParams_two_le_J S h) s h (i, j)))‖ ≤ S.epsN h)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard (schedParams_two_le_J S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxRowField (schedParams_two_le_J S h) s h (schedParams S h).a score sd.rounds) k u -
          directCoarsePicard (schedParams_two_le_J S h) s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hexact : ∀ q : Fin (schedParams S h).J, ∀ t ∈ directCoarsePanel (schedParams S h).J s h q,
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1)) d
        (directCoarsePanel (schedParams S h).J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard (schedParams_two_le_J S h) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse (schedParams S h).a
          (dirApproxValNode (schedParams_Nval_pos S h) s h)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1))) score sd.residual i j -
        Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
          (dirApproxValPoint (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
            (dirApproxVCache (schedParams S h) s score z sd)
            (dirApproxCoarseStoredRecurrence (schedParams_two_le_J S h) s h z
              (dirApproxVCache (schedParams S h) s score z sd) (schedParams S h).a score
              sd.rounds (K + 1)) i j)‖ ≤ S.epsN h) :
    (dirApproxCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h z
      sd score).accepted = true := by
  have hmom := SchedGuards.momGuards S hhi
  have h3 : 3 * h ≤ Real.log 2 := S.three_h_le_log_two hlo hhi
  have hmarg := S.mixed_margin hκmix hh hhi hθc
  have hstart := dirComp_decision_startCov (prior := prior) (schedParams_two_le_J S h) s h score z sd hmom hlocS
    hsideS hgoodS hCS
  have hm : ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤ S.epsN h :=
    (show ‖dirApproxVCache (schedParams S h) s score z sd - Channel.posteriorMean prior s z‖ ≤ S.Ec h from
      hstart.2).trans (S.Ec_le_epsN hB.Kest_ge hhi)
  exact dirApprox_completeness_accepted prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score z sd (schedPropConsts S h) (schedMixedConsts S h) hmom hh h3
    hlocS hsideS hgoodS hCS hlocE hsideE hgoodE hAE (2 * θc / S.L2) hgoodM hscoreM hjcM hmarg hlocA hsideA
    hgoodA hAA K L (S.epsN h) r S.A.CL S.A.Cest (S.epsN h)
    (schedResidualCompHyp' S hB prior hh hhi s score z sd K hKJ hL0 hhL hr hm hestn hLip hexact hmval)

end Final

end SqrtDiffusion.Algorithm.DirectApprox
