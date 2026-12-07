import SqrtDiffusion.Complexity.V3Count.Sum

/-! # `prop:virtual-failures` (`top_down_proof.tex`, l. 1926--1932, proof l. 2075--2077)

`docs/implementation/V3-count.md`.  For the exact diffusion `Z` (a process with `Z_s ∼ q_s` for every `s`), the virtual failure at a
potential interval of the grid `V3Grid.ofReference S.sched` is the failure of one of (V1)--(V4) at `Z_s`
(`virtualFailure`), and `𝓕_h = V3Grid.failRV` counts them over the intervals of one length.

* `virtual_failures`: for every coarse length `h = h_c/2^i`,
  `E 𝓕_h ≤ K_vf (1 + L_u)(d⋆ h + e^{-𝔏₁}/h)` with the explicit constant `K_vf = virtualFailureConst S c_v`, and `𝓕_h ≤ L_u/h`
  (`V3Grid.failRV_le`).
* `virtual_failures_exponent`: `K_vf ≤ 𝔏₂^{C_vf}` for a natural number `C_vf` depending only on `S` and `c_v`: the document's
  `E 𝓕_h ≤ 𝔏₂^C (1 + L_u)(d⋆ h + e^{-c𝔏₁}/h)` with `c = 1`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Complexity.V3Mmse

variable {S : DirApproxSchedData}

/-- `(1 + h c L)/(h (cL)²) ≤ 2h/(c² ε²)` for `ε = hL` and `cε ≤ 1`. -/
theorem covTailCoef_le {h L c ε : ℝ} (hh : 0 < h) (hL : 0 < L) (hc : 0 < c) (hε : h * L = ε)
    (hcε : c * ε ≤ 1) : covTailCoef h (c * L) ≤ 2 * h / (c ^ 2 * ε ^ 2) := by
  have hε0 : 0 < ε := by rw [← hε]; positivity
  unfold covTailCoef
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  subst hε
  have : 0 ≤ h ^ 2 * c ^ 2 * L ^ 2 := by positivity
  nlinarith [mul_nonneg this (sub_nonneg.2 hcε)]

/-- The constant `K_B` with `failCoef ≤ h K_B`. -/
def failConst (S : DirApproxSchedData) (cv : ℝ) : ℝ :=
  2 * (1 + Real.exp 1) * S.L2 ^ 8 / cv ^ 2 + 27 * S.L2 / cv +
    2 * (S.J : ℝ) ^ 3 * (Real.exp (3 / 2) * (8 * S.L2 ^ 8 / cv ^ 2) +
      Real.exp (3 / 2) * (4 * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv))

theorem failConst_nonneg {cv : ℝ} (hcv : 0 < cv) : 0 ≤ failConst S cv := by
  have hL2 := S.L2_pos
  have hA := coarseTrajectoryA_pos
  have hC : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
  unfold failConst
  positivity

/-- `failCoef ≤ h K_B` on the coarse step sizes. -/
theorem failCoef_le {h cv : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) :
    failCoef S h cv ≤ h * failConst S cv := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL := S.tol_pos h
  have hL2 := S.L2_pos
  have hL2b := S.L2_ge_big
  set L := S.tol h with hLdef
  have hprod : h * L = 1 / S.L2 ^ 4 := (S.scale hlo hhi).product
  set ε := 1 / S.L2 ^ 4 with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ S.L2) 4]
  have hε2 : 1 / ε ^ 2 = S.L2 ^ 8 := by
    rw [hεdef]; field_simp
  -- the covariance tail coefficients
  have h1 : covTailCoef h (cv * L) ≤ 2 * h * S.L2 ^ 8 / cv ^ 2 := by
    refine (covTailCoef_le hh hL hcv0 hprod (by nlinarith)).trans (le_of_eq ?_)
    rw [div_eq_mul_one_div (2 * h), mul_div_assoc, one_div, mul_inv, ← one_div, ← one_div, hε2]
    ring
  have h2 : covTailCoef h (cv * L / 2) ≤ 8 * h * S.L2 ^ 8 / cv ^ 2 := by
    have : cv * L / 2 = (cv / 2) * L := by ring
    rw [this]
    refine (covTailCoef_le hh hL (by positivity) hprod (by nlinarith)).trans (le_of_eq ?_)
    rw [div_eq_mul_one_div (2 * h), mul_div_assoc, one_div, mul_inv, ← one_div, ← one_div, hε2]
    field_simp
    ring
  -- the displacement term
  have h3 : 4 * auxDelta S h / Real.sqrt (cv * L) ≤ h * (4 * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 /
      Real.sqrt cv) := by
    unfold auxDelta coarseTrajectoryDelta
    have hcvs : 0 < Real.sqrt cv := Real.sqrt_pos.mpr hcv0
    have hLs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    have hL2s : 1 ≤ Real.sqrt S.L2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have e1 : Real.sqrt (cv * L) = Real.sqrt cv * Real.sqrt L := Real.sqrt_mul hcv0.le L
    have e2 : Real.sqrt (L / S.L2) = Real.sqrt L / Real.sqrt S.L2 := Real.sqrt_div hL.le S.L2
    rw [e1, e2]
    have hA := coarseTrajectoryA_pos
    have hC : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
    have hJ : (0 : ℝ) < S.J := by exact_mod_cast S.sched.common.J_pos
    have hLs' : Real.sqrt S.L2 ≠ 0 := by positivity
    have hrhs : 0 ≤ h * (4 * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv) := by positivity
    have key : 4 * (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h * (Real.sqrt L / Real.sqrt S.L2)) /
        (Real.sqrt cv * Real.sqrt L) = h * (4 * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv) /
          Real.sqrt S.L2 := by
      field_simp
    rw [key]
    exact div_le_self hrhs hL2s
  have hcov := (show 0 ≤ covTailCoef h (cv * L) by unfold covTailCoef; positivity)
  have hcov2 := (show 0 ≤ covTailCoef h (cv * L / 2) by unfold covTailCoef; positivity)
  have hexp := Real.exp_pos (3 / 2)
  have hJ3 : 0 ≤ 2 * (S.J : ℝ) ^ 3 := by positivity
  unfold failCoef auxCoef failConst
  have hb1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + Real.exp 1)
  have hb2 : Real.exp (3 / 2) * covTailCoef h (cv * L / 2) + Real.exp (3 / 2) * (4 * auxDelta S h / Real.sqrt (cv * L)) ≤
      Real.exp (3 / 2) * (8 * h * S.L2 ^ 8 / cv ^ 2) + Real.exp (3 / 2) * (h * (4 * coarseTrajectoryA *
        S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv)) :=
    add_le_add (mul_le_mul_of_nonneg_left h2 hexp.le) (mul_le_mul_of_nonneg_left h3 hexp.le)
  have hb3 := mul_le_mul_of_nonneg_left hb2 hJ3
  have e : (2 * h * S.L2 ^ 8 / cv ^ 2) * (1 + Real.exp 1) + 27 * h * S.L2 / cv + 2 * (S.J : ℝ) ^ 3 *
      (Real.exp (3 / 2) * (8 * h * S.L2 ^ 8 / cv ^ 2) + Real.exp (3 / 2) * (h * (4 * coarseTrajectoryA *
        S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv))) =
      h * (2 * (1 + Real.exp 1) * S.L2 ^ 8 / cv ^ 2 + 27 * S.L2 / cv +
        2 * (S.J : ℝ) ^ 3 * (Real.exp (3 / 2) * (8 * S.L2 ^ 8 / cv ^ 2) +
          Real.exp (3 / 2) * (4 * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 / Real.sqrt cv))) := by
    ring
  rw [← e]
  linarith


/-- The constant `K_vf` of `prop:virtual-failures`. -/
def virtualFailureConst (S : DirApproxSchedData) (cv : ℝ) : ℝ :=
  1 + 1024 * failConst S cv + 23040 * S.L2 / cv

theorem one_le_virtualFailureConst {cv : ℝ} (hcv : 0 < cv) : 1 ≤ virtualFailureConst S cv := by
  have := failConst_nonneg (S := S) hcv
  have := S.L2_pos
  unfold virtualFailureConst
  have : 0 ≤ 23040 * S.L2 / cv := by positivity
  linarith

variable {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **`prop:virtual-failures`** (`eq:virtual-failures`): for every coarse length `h = h_c/2^i`,
`E 𝓕_h ≤ K_vf (1 + L_u)(d⋆ h + e^{-𝔏₁}/h)`, where the expectation is over a process `Z` with `Z_s ∼ q_s` for every `s`
(the exact diffusion) and `𝓕_h` counts the potential intervals of length `h` with a virtual failure
(`¬ VirtualCerts` at `Z_s`).  The deterministic half `𝓕_h ≤ L_u/h` is `V3Grid.failRV_le`. -/
theorem virtual_failures (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) (hsmall : AuxDisplacementSmall S cv)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)}
    (hZm : ∀ p ∈ (V3Grid.ofReference S.sched).coarse, Measurable (Z ((V3Grid.ofReference S.sched).start p)))
    (hZ : ∀ p ∈ (V3Grid.ofReference S.sched).coarse,
      μ.map (Z ((V3Grid.ofReference S.sched).start p)) = Channel.outputLaw prior ((V3Grid.ofReference S.sched).start p))
    {i : ℕ} (hi : i < (V3Grid.ofReference S.sched).fineDepth) :
    ∫ ω, (V3Grid.ofReference S.sched).failRV (virtualFailure S prior cv Z) i ω ∂μ ≤
      virtualFailureConst S cv * (1 + (V3Grid.ofReference S.sched).span) *
        (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
          Real.exp (-1 * S.L1) / (V3Grid.ofReference S.sched).mesh i) := by
  set G := V3Grid.ofReference S.sched with hG
  set h := G.mesh i with hh
  have hh0 : 0 < h := G.mesh_pos i
  rw [expected_failRV_eq S cv hZm hZ hi]
  set N := G.rootCount * 2 ^ i with hNdef
  have hdstar : 0 ≤ S.data.dstar := (zero_le_one).trans S.data.one_le_dstar
  have hspan := G.span_pos
  have hK1 := one_le_virtualFailureConst (S := S) hcv0
  have hfc := failConst_nonneg (S := S) hcv0
  have hL2 := S.L2_pos
  have hexp : 0 ≤ Real.exp (-1 * S.L1) := (Real.exp_pos _).le
  have hexp' : Real.exp (-1 * S.L1) = Real.exp (-S.L1) := by rw [neg_one_mul]
  have hKfull : 1024 * failConst S cv + 23040 * S.L2 / cv ≤ virtualFailureConst S cv := by
    unfold virtualFailureConst; linarith
  have hBq : 0 ≤ Real.exp (-1 * S.L1) / h := by positivity
  have hA : 0 ≤ S.data.dstar * h := by positivity
  rcases Nat.eq_zero_or_pos G.rootCount with hr0 | hr
  · have hN0 : N = 0 := by rw [hNdef, hr0, zero_mul]
    rw [hN0]
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have hmain := sum_failure_prob_le hprior hd hcv0 hcv1 hsmall hi
  refine hmain.trans ?_
  have hNh : (N : ℝ) * h ≤ G.span := card_mul_mesh_le i
  have hlo : S.hF ≤ h := (G.hF_lt_mesh (p := ⟨i, 0⟩) (G.mem_coarse.2 ⟨hi, by
    exact Nat.mul_pos hr (Nat.two_pow_pos i)⟩)).le
  have hhi : h ≤ S.hC := G.mesh_le_hC i
  have hfcb := failCoef_le hlo hhi hcv0 hcv1
  have hfc0 := failCoef_nonneg (S := S) hh0 hcv0
  have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNle : (N : ℝ) ≤ G.span / h := by rw [le_div_iff₀ hh0]; exact hNh
  -- the three terms
  have T1 : (N : ℝ) * Real.exp (-S.L1) ≤ G.span * (Real.exp (-1 * S.L1) / h) := by
    rw [hexp']
    calc (N : ℝ) * Real.exp (-S.L1) ≤ G.span / h * Real.exp (-S.L1) :=
          mul_le_mul_of_nonneg_right hNle (Real.exp_pos _).le
      _ = _ := by ring
  have T2 : 1024 * S.data.dstar * (1 + N * h) * failCoef S h cv ≤
      1024 * failConst S cv * ((1 + G.span) * (S.data.dstar * h)) := by
    have h1 : 1024 * S.data.dstar * (1 + N * h) ≤ 1024 * S.data.dstar * (1 + G.span) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc 1024 * S.data.dstar * (1 + N * h) * failCoef S h cv ≤
        1024 * S.data.dstar * (1 + G.span) * (h * failConst S cv) :=
          mul_le_mul h1 hfcb hfc0 (by positivity)
      _ = _ := by ring
  have T3 : S.L2 / cv * (23040 * h ^ 2 * S.data.dstar) * N ≤
      23040 * S.L2 / cv * (G.span * (S.data.dstar * h)) := by
    have : (23040 * h ^ 2 * S.data.dstar) * N = 23040 * (S.data.dstar * h) * (N * h) := by ring
    calc S.L2 / cv * (23040 * h ^ 2 * S.data.dstar) * N = S.L2 / cv * ((23040 * h ^ 2 * S.data.dstar) * N) := by ring
      _ = S.L2 / cv * (23040 * (S.data.dstar * h) * (N * h)) := by rw [this]
      _ ≤ S.L2 / cv * (23040 * (S.data.dstar * h) * G.span) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNh (by positivity)) (by positivity)
      _ = _ := by ring
  have hXA : 0 ≤ (1 + G.span) * (S.data.dstar * h) := by positivity
  have hXB : 0 ≤ (1 + G.span) * (Real.exp (-1 * S.L1) / h) := by positivity
  have hspan1 : G.span ≤ 1 + G.span := by linarith
  have c1 : G.span * (Real.exp (-1 * S.L1) / h) ≤ (1 + G.span) * (Real.exp (-1 * S.L1) / h) :=
    mul_le_mul_of_nonneg_right hspan1 hBq
  have c3 : 23040 * S.L2 / cv * (G.span * (S.data.dstar * h)) ≤
      23040 * S.L2 / cv * ((1 + G.span) * (S.data.dstar * h)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hspan1 hA) (by positivity)
  have hfin : (1 + G.span) * (Real.exp (-1 * S.L1) / h) +
      1024 * failConst S cv * ((1 + G.span) * (S.data.dstar * h)) +
      23040 * S.L2 / cv * ((1 + G.span) * (S.data.dstar * h)) ≤
      virtualFailureConst S cv * (1 + G.span) * (S.data.dstar * h + Real.exp (-1 * S.L1) / h) := by
    have hk2 : (1024 * failConst S cv + 23040 * S.L2 / cv) * ((1 + G.span) * (S.data.dstar * h)) ≤
        virtualFailureConst S cv * ((1 + G.span) * (S.data.dstar * h)) :=
      mul_le_mul_of_nonneg_right hKfull hXA
    have hk1 : 1 * ((1 + G.span) * (Real.exp (-1 * S.L1) / h)) ≤
        virtualFailureConst S cv * ((1 + G.span) * (Real.exp (-1 * S.L1) / h)) :=
      mul_le_mul_of_nonneg_right hK1 hXB
    nlinarith
  linarith


/-- The constant `K₀` (independent of `𝔏₁`, `𝔏₂`) with `K_vf ≤ K₀ 𝔏₂^{11}`. -/
def virtualFailureConstBase (S : DirApproxSchedData) (cv : ℝ) : ℝ :=
  1 + 1024 * (2 * (1 + Real.exp 1) / cv ^ 2 + 27 / cv + 16 * Real.exp (3 / 2) * (S.c.C0 + 1) ^ 3 / cv ^ 2 +
    8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.c.C0 + 1) ^ 7 / Real.sqrt cv) + 23040 / cv

theorem virtualFailureConst_le {cv : ℝ} (hcv : 0 < cv) :
    virtualFailureConst S cv ≤ virtualFailureConstBase S cv * S.L2 ^ 11 := by
  have hL2 := S.L2_pos
  have hL2b : 1 ≤ S.L2 := by have := S.sixteen_le_L2; linarith
  have hC0 := S.c.one_le_C0
  have hA := coarseTrajectoryA_pos
  have hCs : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
  have hJpos : (0 : ℝ) ≤ S.J := Nat.cast_nonneg _
  have hJ : (S.J : ℝ) ≤ (S.c.C0 + 1) * S.L2 :=
    S.sched.common.dispatch_J_le.trans (mul_le_mul_of_nonneg_left S.L1_le_L2
      (show (0 : ℝ) ≤ S.c.C0 + 1 by linarith))
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (S.c.C0 + 1) ^ 3 * S.L2 ^ 3 := by
    have := pow_le_pow_left₀ hJpos hJ 3; rwa [mul_pow] at this
  have hJ7 : (S.J : ℝ) ^ 7 ≤ (S.c.C0 + 1) ^ 7 * S.L2 ^ 7 := by
    have := pow_le_pow_left₀ hJpos hJ 7; rwa [mul_pow] at this
  have p8 : S.L2 ^ 8 ≤ S.L2 ^ 11 := pow_le_pow_right₀ hL2b (by norm_num)
  have p1 : S.L2 ≤ S.L2 ^ 11 := by
    calc S.L2 = S.L2 ^ 1 := (pow_one _).symm
      _ ≤ S.L2 ^ 11 := pow_le_pow_right₀ hL2b (by norm_num)
  have p0 : (1 : ℝ) ≤ S.L2 ^ 11 := one_le_pow₀ hL2b
  have p7 : S.L2 ^ 7 ≤ S.L2 ^ 11 := pow_le_pow_right₀ hL2b (by norm_num)
  have hcvs : 0 < Real.sqrt cv := Real.sqrt_pos.mpr hcv
  have he := (Real.exp_pos 1).le
  have he2 := (Real.exp_pos (3 / 2)).le
  have hC03 : 0 ≤ (S.c.C0 + 1) ^ 3 := by positivity
  have hC07 : 0 ≤ (S.c.C0 + 1) ^ 7 := by positivity
  -- the four pieces of `failConst`
  have Ta : 2 * (1 + Real.exp 1) * S.L2 ^ 8 / cv ^ 2 ≤ (2 * (1 + Real.exp 1) / cv ^ 2) * S.L2 ^ 11 := by
    have : 2 * (1 + Real.exp 1) * S.L2 ^ 8 / cv ^ 2 = (2 * (1 + Real.exp 1) / cv ^ 2) * S.L2 ^ 8 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left p8 (by positivity)
  have Tb : 27 * S.L2 / cv ≤ (27 / cv) * S.L2 ^ 11 := by
    have : 27 * S.L2 / cv = (27 / cv) * S.L2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left p1 (by positivity)
  have Tc : 16 * Real.exp (3 / 2) * (S.J : ℝ) ^ 3 * S.L2 ^ 8 / cv ^ 2 ≤
      (16 * Real.exp (3 / 2) * (S.c.C0 + 1) ^ 3 / cv ^ 2) * S.L2 ^ 11 := by
    have h1 : (S.J : ℝ) ^ 3 * S.L2 ^ 8 ≤ (S.c.C0 + 1) ^ 3 * S.L2 ^ 11 := by
      calc (S.J : ℝ) ^ 3 * S.L2 ^ 8 ≤ ((S.c.C0 + 1) ^ 3 * S.L2 ^ 3) * S.L2 ^ 8 :=
            mul_le_mul_of_nonneg_right hJ3 (by positivity)
        _ = (S.c.C0 + 1) ^ 3 * S.L2 ^ 11 := by ring
    have e : 16 * Real.exp (3 / 2) * (S.J : ℝ) ^ 3 * S.L2 ^ 8 / cv ^ 2 =
        (16 * Real.exp (3 / 2) / cv ^ 2) * ((S.J : ℝ) ^ 3 * S.L2 ^ 8) := by ring
    rw [e]
    calc (16 * Real.exp (3 / 2) / cv ^ 2) * ((S.J : ℝ) ^ 3 * S.L2 ^ 8) ≤
        (16 * Real.exp (3 / 2) / cv ^ 2) * ((S.c.C0 + 1) ^ 3 * S.L2 ^ 11) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have Td : 8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 7 / Real.sqrt cv ≤
      (8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.c.C0 + 1) ^ 7 / Real.sqrt cv) * S.L2 ^ 11 := by
    have h1 : (S.J : ℝ) ^ 7 ≤ (S.c.C0 + 1) ^ 7 * S.L2 ^ 11 :=
      hJ7.trans (mul_le_mul_of_nonneg_left p7 hC07)
    have e : 8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 7 / Real.sqrt cv =
        (8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar / Real.sqrt cv) * (S.J : ℝ) ^ 7 := by ring
    rw [e]
    calc (8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar / Real.sqrt cv) * (S.J : ℝ) ^ 7 ≤
        (8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar / Real.sqrt cv) * ((S.c.C0 + 1) ^ 7 * S.L2 ^ 11) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hfc : failConst S cv ≤ (2 * (1 + Real.exp 1) / cv ^ 2 + 27 / cv +
      16 * Real.exp (3 / 2) * (S.c.C0 + 1) ^ 3 / cv ^ 2 +
      8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.c.C0 + 1) ^ 7 / Real.sqrt cv) * S.L2 ^ 11 := by
    have e : failConst S cv = 2 * (1 + Real.exp 1) * S.L2 ^ 8 / cv ^ 2 + 27 * S.L2 / cv +
        16 * Real.exp (3 / 2) * (S.J : ℝ) ^ 3 * S.L2 ^ 8 / cv ^ 2 +
        8 * Real.exp (3 / 2) * coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 7 / Real.sqrt cv := by
      unfold failConst; ring
    rw [e]
    linarith
  unfold virtualFailureConst virtualFailureConstBase
  have h23 : 23040 * S.L2 / cv ≤ (23040 / cv) * S.L2 ^ 11 := by
    have : 23040 * S.L2 / cv = (23040 / cv) * S.L2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left p1 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hfc (by norm_num : (0 : ℝ) ≤ 1024)]

/-- The exponent `C_vf = ⌈K₀⌉ + 11` of `E 𝓕_h ≤ 𝔏₂^{C_vf} (1 + L_u)(d⋆ h + e^{-𝔏₁}/h)`; it depends only on the absolute constants
(`C_0`, `C_*`, `c_v`, the constant `A` of `coarseTrajectoryDelta`). -/
def virtualFailureExponent (S : DirApproxSchedData) (cv : ℝ) : ℕ :=
  ⌈virtualFailureConstBase S cv⌉₊ + 11

/-- **`E 𝓕_h ≤ 𝔏₂^C (1 + L_u)(d⋆ h + e^{-𝔏₁}/h)`**: `K_vf ≤ 𝔏₂^{C_vf}`. -/
theorem virtualFailureConst_le_pow {cv : ℝ} (hcv : 0 < cv) :
    virtualFailureConst S cv ≤ S.L2 ^ virtualFailureExponent S cv := by
  have hK0 : 0 ≤ virtualFailureConstBase S cv := by
    have hC0 := S.c.one_le_C0
    have hA := coarseTrajectoryA_pos
    have hCs : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
    have hcvs : 0 < Real.sqrt cv := Real.sqrt_pos.mpr hcv
    unfold virtualFailureConstBase
    positivity
  refine (virtualFailureConst_le hcv).trans ?_
  unfold virtualFailureExponent
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (V3GridCountSchedule.const_le_L2_pow S hK0) (by have := S.L2_pos; positivity)

end SqrtDiffusion.Complexity.V3Count
