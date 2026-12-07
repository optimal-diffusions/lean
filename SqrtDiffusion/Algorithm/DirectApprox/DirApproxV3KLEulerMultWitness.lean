import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSmallWitness
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultExp

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small.EulerMult
open SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

lemma compShiftNum_mono {c K R δ δ' : ℝ} (h : CompShiftNum c K R δ) (h0 : 0 ≤ δ') (hle : δ' ≤ δ) :
    CompShiftNum c K R δ' where
  hc := h.hc
  hK := h.hK
  hR := h.hR
  hKR := h.hKR
  hradius := h.hradius
  hδR := (mul_le_mul_of_nonneg_right hle h.hR).trans h.hδR
  hδq := (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) h.hc.le).trans h.hδq

/-- the exact-score auxiliary point of the Dirac witness is the starting point -/
lemma exactAux0 (s : ℝ) (z : E) (kk : Fin (schedParams S hc0).K) (pp : Posterior.HullIndex (schedParams S hc0).J) :
    dirKLExactAux S P0 s hc0 z kk pp = z := by
  unfold dirKLExactAux directComputedAuxPoint
  have hs : directCoarseSamples (schedParams_two_le_J S hc0) s hc0 (Channel.posteriorMean P0 s z)
      (Channel.posteriorMean P0)
      (directCoarsePicard (schedParams_two_le_J S hc0) s hc0 z (Channel.posteriorMean P0 s z)
        (Channel.posteriorMean P0) kk) = fun _ _ => 0 := by
    funext i j
    simp [directCoarseSamples, directCenteredField, mean0']
  rw [hs]
  have hc : coarseCoefficient (schedParams_two_le_J S hc0) (fun (_ _ : Fin (schedParams S hc0).J) => (0 : E)) = fun _ _ => 0 := by
    funext i r
    simp [coarseCoefficient, lobattoChebyshevCoefficient]
  rw [hc]
  simp [mean0]

/-! ### numeric guards -/

noncomputable def Da : ℝ := (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * hc0 * S.epsN hc0
noncomputable def cG : ℝ := 1 / 2880
noncomputable def KG : ℝ := 6160 * S.d1
noncomputable def RG : ℝ := Real.sqrt (2 / cG * (KG + 1 + Real.log (4 / cG)))

lemma cG_bounds : 1 / 10 ^ 9 ≤ cG ∧ cG ≤ 1 / 2880 := by unfold cG; constructor <;> norm_num

lemma KG_ge : 6160 ≤ KG := by
  unfold KG; have := S.sched.common.one_lt_d1; nlinarith

lemma RG_sq : RG ^ 2 = 2 / cG * (KG + 1 + Real.log (4 / cG)) := by
  have hl := log_four_div_le cG_bounds.1 cG_bounds.2
  have hK := KG_ge
  unfold RG
  rw [Real.sq_sqrt]
  have : (0:ℝ) < cG := by unfold cG; norm_num
  exact mul_nonneg (by positivity) (by linarith [hl.1])

lemma RG_sq_le : RG ^ 2 ≤ 5760 * 6184 * S.d1 := by
  have hl := log_four_div_le cG_bounds.1 cG_bounds.2
  have hd1 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
  rw [RG_sq]
  have e : 2 / cG = 5760 := by unfold cG; norm_num
  rw [e]
  unfold KG
  nlinarith

lemma one_le_RG : 1 ≤ RG := by
  have h1 := RG_sq
  have h2 := KG_ge
  have hl := log_four_div_le cG_bounds.1 cG_bounds.2
  have e : 2 / cG = 5760 := by unfold cG; norm_num
  have : 1 ≤ RG ^ 2 := by rw [h1, e]; nlinarith [hl.1]
  have hR0 : 0 ≤ RG := Real.sqrt_nonneg _
  nlinarith

lemma Da_nonneg : 0 ≤ Da := by
  unfold Da
  have := S.sched.hC_pos
  have := S.epsN_nonneg hc0
  have := S.X.Cstar_ge
  positivity

lemma Da_le : Da ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by
  have hC32 : S.X.Cstar = 32 := rfl
  have hcr : S.A.cRho = 1 := rfl
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
  have hJ2 : (1:ℝ) ≤ (S.J : ℝ) ^ 2 := one_le_pow₀ hJ
  have hx : 0 ≤ hc0 * S.epsN hc0 := by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity
  unfold Da
  rw [hC32, hcr]
  have hfac : 6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2 ≤ 966 * (S.J : ℝ) ^ 2 := by nlinarith
  calc (6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2) * hc0 * S.epsN hc0
      = (6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2) * (hc0 * S.epsN hc0) := by ring
    _ ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := mul_le_mul_of_nonneg_right hfac hx

lemma J4_le : (S.J : ℝ) ^ 4 ≤ 16 * S.L2 := by
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have h4 : (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := pow_le_pow_left₀ hJ0 hJ2 4
  calc (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := h4
    _ = 16 * S.L1 ^ 8 := by ring
    _ ≤ 16 * S.L2 := by linarith

lemma DaR_sq_le : (Da * RG) ^ 2 ≤ 1e-60 := by
  have hx2 := yE2
  have hd1 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
  have hL2 := S.L2_pos
  have hL2h := L2_huge
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hJ4 := J4_le
  have hR0 : 0 ≤ RG := Real.sqrt_nonneg _
  have hDa := Da_le
  have hDa0 := Da_nonneg
  have hx0 : 0 ≤ hc0 * S.epsN hc0 := by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity
  have h1 : (Da * RG) ^ 2 ≤ (966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) * RG) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDa hR0) 2
  have e1 : (966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) * RG) ^ 2 =
      966 ^ 2 * (S.J : ℝ) ^ 4 * (hc0 * S.epsN hc0) ^ 2 * RG ^ 2 := by ring
  rw [e1, hx2] at h1
  refine h1.trans ?_
  have h2 : 966 ^ 2 * (S.J : ℝ) ^ 4 * (S.c.ca / (S.d1 * S.L2 ^ 14)) * RG ^ 2 ≤
      966 ^ 2 * (S.J : ℝ) ^ 4 * (S.c.ca / (S.d1 * S.L2 ^ 14)) * (5760 * 6184 * S.d1) :=
    mul_le_mul_of_nonneg_left RG_sq_le (by positivity)
  refine h2.trans ?_
  have e2 : 966 ^ 2 * (S.J : ℝ) ^ 4 * (S.c.ca / (S.d1 * S.L2 ^ 14)) * (5760 * 6184 * S.d1) =
      (966 ^ 2 * 5760 * 6184) * (S.J : ℝ) ^ 4 * S.c.ca / S.L2 ^ 14 := by
    field_simp
  rw [e2, div_le_iff₀ (by positivity)]
  have h3 : (966 ^ 2 * 5760 * 6184) * (S.J : ℝ) ^ 4 * S.c.ca ≤ (966 ^ 2 * 5760 * 6184) * (16 * S.L2) * 1 := by
    have : (S.J : ℝ) ^ 4 * S.c.ca ≤ (16 * S.L2) * 1 :=
      mul_le_mul hJ4 (by linarith) hca0.le (by positivity)
    nlinarith
  refine h3.trans ?_
  have h13 : S.L2 ^ 2 ≤ S.L2 ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : (10:ℝ) ^ 100 * S.L2 ≤ S.L2 ^ 2 := by nlinarith
  nlinarith

lemma Da_sq_le : Da ^ 2 ≤ 1e-60 := by
  have h := DaR_sq_le
  have h1 := one_le_RG
  have hD := Da_nonneg
  have : Da ≤ Da * RG := by nlinarith
  have : Da ^ 2 ≤ (Da * RG) ^ 2 := pow_le_pow_left₀ hD this 2
  linarith

lemma compShift_Da : CompShiftNum cG KG RG Da where
  hc := by unfold cG; norm_num
  hK := by have := KG_ge; linarith
  hR := Real.sqrt_nonneg _
  hKR := by
    rw [RG_sq]
    have := log_four_div_le cG_bounds.1 cG_bounds.2
    have hK := KG_ge
    have e : 2 / cG = 5760 := by unfold cG; norm_num
    rw [e]; nlinarith [this.1]
  hradius := by
    rw [RG_sq]
    have : (0:ℝ) < cG := by unfold cG; norm_num
    apply le_of_eq
    field_simp
  hδR := by
    have h := DaR_sq_le
    have hz0 : 0 ≤ Da * RG := mul_nonneg Da_nonneg (Real.sqrt_nonneg _)
    have hv : Da * RG ≤ 1e-30 := by
      apply le_of_sq_le_sq _ (by norm_num)
      nlinarith
    have hlog2 := Real.log_two_gt_d9
    unfold eulerTiltCommonRadius
    show _ ≤ min (Real.log 2) (min 1 (min (cG / 2304) (Real.sqrt cG / 768)))
    have hc0' : (0:ℝ) < cG := by unfold cG; norm_num
    refine le_min (by linarith) (le_min (by linarith) (le_min (by unfold cG at *; linarith) ?_))
    have hs : cG ≤ Real.sqrt cG := by
      calc cG = Real.sqrt (cG ^ 2) := (Real.sqrt_sq hc0'.le).symm
        _ ≤ Real.sqrt cG := Real.sqrt_le_sqrt (by unfold cG; norm_num)
    have : cG / 2304 ≤ Real.sqrt cG / 768 := by linarith
    refine le_trans ?_ this
    unfold cG at *
    linarith
  hδq := by
    have h := Da_sq_le
    have hc0' : (0:ℝ) < cG := by unfold cG; norm_num
    rw [div_le_one hc0']
    unfold cG at *
    linarith


/-! ### the comparison data -/

lemma tol_ge : S.L2 ^ 3 ≤ S.tol hc0 := by
  rw [tolC]
  have h1 := n0L1_pos
  have h2 := S.L1_ge
  have h3 := S.sched.n0_pos
  have : (1:ℝ) ≤ S.sched.n0 + S.L1 := by linarith
  have h4 : 0 < S.L2 ^ 3 := pow_pos S.L2_pos 3
  nlinarith

lemma hκ4 : S.X.κ = 1 / 4 := rfl

lemma h_small : 12 * hc0 ≤ 1 / 4 := by
  have := hκL0
  have h1 : (1:ℝ) ≤ max 1 (632 * (12 * S.tol hc0)) := le_max_left _ _
  have := S.sched.hC_pos
  nlinarith

lemma h_L2 : hc0 ≤ 1 / S.L2 ^ 7 := by
  have h4 : hc0 = 1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7) := rfl
  have h1 := n0L1_pos
  have h2 := S.L1_ge
  have h3 := S.sched.n0_pos
  have hL := S.L2_pos
  rw [h4]
  apply one_div_le_one_div_of_le (by positivity)
  have : (1:ℝ) ≤ S.sched.n0 + S.L1 := by linarith
  nlinarith [pow_pos hL 7]

lemma h_sq_d1 : hc0 ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
  have hh := S.sched.hC_pos
  have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le (le_refl S.hC)
  have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; have := S.L2_ge_big; have := S.d1_pos; nlinarith
  have : hc0 ^ 2 * S.d1 ≤ hc0 ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
  refine (this.trans h2).trans ?_
  have hL := S.L2_ge_big
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))

lemma hx_le : hc0 * S.epsN hc0 ≤ 1 / S.L2 ^ 7 := by
  have hx2 := yE2
  have hd1 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
  have hL := S.L2_pos
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hx0 : 0 ≤ hc0 * S.epsN hc0 := by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [hx2, div_pow, one_pow, show ((S.L2 ^ 7) ^ 2) = S.L2 ^ 14 by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hL 14]

lemma Ec_sq_le_tol : S.Ec hc0 ^ 2 ≤ S.tol hc0 / S.L2 ^ 3 := by
  have h0 := S.Ec_nonneg hc0
  have h1 := S.Ec_le (le_refl S.hC)
  have hL := S.L2_pos
  have ht := S.tol_pos hc0
  have h3 : S.Ec hc0 ^ 2 ≤ (Real.sqrt (S.tol hc0 / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (Real.sqrt (S.tol hc0 / S.L2) / S.L2) ^ 2 = S.tol hc0 / S.L2 ^ 3 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  linarith

lemma Ec_le_epsN' : S.Ec hc0 ≤ S.epsN hc0 := S.Ec_le_epsN compBoundsX.Kest_ge le_rfl

theorem rejKL0c (c0' : ℝ) (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∉ dirKLKLRejFlag P0 Pc s hc0 sc klSm c0' := by
  intro hq
  have hdec := decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q (.eulerCov (Fin.last Pc.J))
  have hdec' : dirApproxV3KLDecision Pc (schedParams_two_le_J S hc0) s hc0 sc q.1 (dirApproxV3KLToSeeds q.2)
      (.eulerCov (Fin.last Pc.J)) = true := hdec
  simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hdec'
  have : dirApproxV3KLVKLDecision Pc s hc0 sc q.1 (dirApproxV3KLToSeeds q.2) = true := by simpa using hdec'.2
  have h2 := hq.1.1
  simp only [Set.mem_ofPred_eq] at h2
  rw [this] at h2
  exact Bool.noConfusion h2

/-! # Non-vacuity of the multiplicative completeness transfer at the committed schedule `S = S2`

`docs/implementation/T5-v3-euler-mult.md`.  Extension of the committed small witness (`DirApproxV3KLSmallWitness`, schedule `S2`, Dirac prior `P0`, exact score `sc`, `h = hc0 = S.hC`)
by the exact-score comparison data `DirKLExactCompMult` of `DirApproxV3KLEulerMultAsm`, for every `B_x ∈ [𝔏₂⁻³, 1]` and `ε ∈ [0, 1]` (`ε ≤ 1/(100 𝔏₂)` for `mK`):

* all guards (`CompShiftNum` at `δ_a`, `hs1`, `mS`, `mA`, `mK`) as in the additive version;
* the margin `mE` for `compEulerFamilyBoundMult` holds **without any window condition on `(n₀, 𝔡₁, 𝔏₂)`** (`mEmult_witness`): it uses only the facts
  `h² 𝔡₁ ≤ 𝔏₂⁻⁷`, `h ≤ 𝔏₂⁻⁷`, `𝔏₂ ≥ 10¹⁰⁰`, `tol ≥ 𝔏₂³`, `E_c² ≤ tol/𝔏₂³` that hold for the schedule, not any relation between `n₀` and `𝔡₁`;
* `wit_completeness_compTransfer_mult`: the completeness theorem `dirKLAsm_completeness_exp_of_exact_derived_wide_mult` instantiated at `S2` (`ϑ = 1/10400`).
-/

/-- the exact-score comparison data for the Dirac witness -/
noncomputable def XwM (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) (Bx ε : ℝ)
    (hBx0 : 0 < Bx) (hBx1 : Bx ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / (100 * S.L2))
    (hmE : 3 * max 1 (4 * compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) +
      (Real.sqrt (compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) +
        3 * max 1 (4 * compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) * (6 * hc0 * S.Ec hc0) + S.Ec hc0) ^ 2 ≤
        Pc.κmom * Pc.L / 20) :
    DirKLExactCompMult P0 Pc (schedParams_two_le_J S hc0) s hc0 sc klSm (S.Ec hc0) (1 / (8 * S.L2)) q where
  Bx := Bx
  ε := ε
  r := 0
  δa := Da
  c := cG
  K := KG
  R := RG
  xe := fun kk pp => dirKLExactAux S P0 s hc0 q.1 kk pp
  hBx := hBx0
  hmS := expmom0 _ _ _ _ (by show (0:ℝ) ≤ 16 * S.d1; have := S.d1_pos; positivity)
  hstartX := by rw [cov0, frob0, Real.sqrt_zero]; exact hBx0.le
  hlookX := by rw [mean0, target0]; exact hBx0.le
  hKLX := by rw [klForward0]; exact hε0
  hauxX := fun kk pp => by rw [mean0, target0]; exact hBx0.le
  hauxD := fun kk pp => by
    rw [exactAux0, mean0]
    simp [Tests.cachedEulerPoint]
  hc := by
    show cG ≤ Posterior.forwardMomentsExp (1 / 32)
    rw [fme32]; unfold cG; norm_num
  hK := by
    show Posterior.forwardMomentsConst (1 / 32) * (16 * S.d1 + 0 ^ 2) ≤ KG
    rw [fmc32]; unfold KG; nlinarith
  hnumE := compShiftNum_mono compShift_Da (by have := S.sched.hC_pos; have := S.Ec_nonneg hc0; positivity) (by
    have h1 := Ec_le_epsN'
    have hh := S.sched.hC_pos
    have h2 : 6 * hc0 * S.Ec hc0 ≤ 6 * hc0 * S.epsN hc0 := by gcongr
    refine h2.trans ?_
    have h3 := Da_nonneg
    have hx : 0 ≤ hc0 * S.epsN hc0 := by have := S.epsN_nonneg hc0; positivity
    have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
    have hC32 : S.X.Cstar = 32 := rfl
    unfold Da
    rw [hC32]
    have : 0 ≤ 10 * 32 * Real.exp S.A.cRho * (S.J : ℝ) ^ 2 := by positivity
    nlinarith)
  hnumA := compShift_Da
  hs1 := by
    show (Real.exp (3 * hc0) - 1) ^ 2 / 2 ≤ Posterior.forwardMomentsExp (1 / 32) / 2
    rw [fme32]
    have hh := S.sched.hC_pos
    have hs := h_small
    obtain ⟨-, -, -, h36, -⟩ := Tests.exp_three_mul_scale_bounds hc0 hh.le (by
      have := Real.log_two_gt_d9; linarith)
    have hL := h_L2
    have hL2 := L2_huge
    have h7 : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
    have : hc0 ^ 2 ≤ 1 / 10 ^ 100 := by
      have h1 : hc0 ^ 2 ≤ (1 / S.L2 ^ 7) ^ 2 := pow_le_pow_left₀ hh.le hL 2
      have h2 : (1 / S.L2 ^ 7) ^ 2 ≤ 1 / 10 ^ 100 := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (10:ℝ) ^ 100 ≤ S.L2 ^ 7 := hL2.trans h7
        nlinarith [pow_pos (show (0:ℝ) < S.L2 by linarith) 7]
      linarith
    nlinarith
  mS := by
    show Bx ≤ S.X.κ * S.tol hc0 / 4
    rw [hκ4]
    have := tol_ge
    have hL2 := L2_huge
    have h3 : (10:ℝ) ^ 100 ≤ S.L2 ^ 3 := hL2.trans (pow_ge_self S.L2 (by linarith) 3 (by norm_num))
    nlinarith
  mE := hmE
  mA := by
    show 3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da + S.Ec hc0) ^ 2 ≤ S.X.κ * S.tol hc0 / 20
    rw [hκ4]
    have hmax : max 1 (4 * Bx) ≤ 4 := max_le (by norm_num) (by linarith)
    have hmax1 : 1 ≤ max 1 (4 * Bx) := le_max_left _ _
    have hsq : Real.sqrt Bx ≤ 1 := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hBx1
    have hsq0 := Real.sqrt_nonneg Bx
    have hD := Da_sq_le
    have hD0 := Da_nonneg
    have hD1 : Da ≤ 1 := by nlinarith
    have hE0 := S.Ec_nonneg hc0
    have hE2 := Ec_sq_le_tol
    have htol := tol_ge
    have hL2 := L2_huge
    have h3 : (10:ℝ) ^ 100 ≤ S.L2 ^ 3 := hL2.trans (pow_ge_self S.L2 (by linarith) 3 (by norm_num))
    have hq : S.Ec hc0 ^ 2 ≤ S.tol hc0 := by
      have : S.tol hc0 / S.L2 ^ 3 ≤ S.tol hc0 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [S.tol_pos hc0]
      linarith
    have h4 : 3 * max 1 (4 * Bx) * Da ≤ 12 := by nlinarith
    have hX : Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da ≤ 13 := by linarith
    have hX0 : 0 ≤ Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da := by positivity
    have hX2 : (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da) ^ 2 ≤ 169 := by nlinarith
    have h5 : (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da + S.Ec hc0) ^ 2 ≤
        2 * (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da) ^ 2 + 2 * S.Ec hc0 ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da - S.Ec hc0)]
    have hEt : S.Ec hc0 ^ 2 ≤ S.tol hc0 * (1 / 10 ^ 100) := by
      refine hE2.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h3) (S.tol_pos hc0).le
    have htol3 : (10:ℝ) ^ 100 ≤ S.tol hc0 := h3.trans htol
    nlinarith

  mK := by
    show ε + 12 * hc0 * S.Ec hc0 * Real.sqrt Bx + 108 * max 1 (4 * Bx) * hc0 ^ 2 * S.Ec hc0 ^ 2 ≤ 1 / (8 * S.L2)
    have hmax : max 1 (4 * Bx) ≤ 4 := max_le (by norm_num) (by linarith)
    have hsq : Real.sqrt Bx ≤ 1 := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hBx1
    have hsq0 := Real.sqrt_nonneg Bx
    have hE0 := S.Ec_nonneg hc0
    have hh := S.sched.hC_pos
    have hE1 := Ec_le_epsN'
    have hx := hx_le
    have hL2 := L2_huge
    have hL := S.L2_pos
    have hxE : hc0 * S.Ec hc0 ≤ 1 / S.L2 ^ 7 := by
      refine le_trans ?_ hx
      exact mul_le_mul_of_nonneg_left hE1 hh.le
    have hxE0 : 0 ≤ hc0 * S.Ec hc0 := by positivity
    have t1 : 12 * hc0 * S.Ec hc0 * Real.sqrt Bx ≤ 12 * (1 / S.L2 ^ 7) := by
      have : 12 * hc0 * S.Ec hc0 * Real.sqrt Bx = 12 * (hc0 * S.Ec hc0) * Real.sqrt Bx := by ring
      rw [this]
      nlinarith
    have t2 : 108 * max 1 (4 * Bx) * hc0 ^ 2 * S.Ec hc0 ^ 2 ≤ 432 * (1 / S.L2 ^ 7) ^ 2 := by
      have e : 108 * max 1 (4 * Bx) * hc0 ^ 2 * S.Ec hc0 ^ 2 = 108 * max 1 (4 * Bx) * (hc0 * S.Ec hc0) ^ 2 := by ring
      rw [e]
      have : (hc0 * S.Ec hc0) ^ 2 ≤ (1 / S.L2 ^ 7) ^ 2 := pow_le_pow_left₀ hxE0 hxE 2
      nlinarith [sq_nonneg (hc0 * S.Ec hc0)]
    have hp7 : 1 / S.L2 ^ 7 ≤ 1 / S.L2 * 1e-90 := by
      rw [show (1:ℝ) / S.L2 * 1e-90 = 1e-90 / S.L2 by ring]
      rw [div_le_div_iff₀ (by positivity) hL]
      have h6 : S.L2 ≤ S.L2 ^ 6 := pow_ge_self S.L2 (by linarith) 6 (by norm_num)
      have : S.L2 ^ 7 = S.L2 * S.L2 ^ 6 := by ring
      rw [this]
      nlinarith [pow_pos hL 6]
    have hp14 : (1 / S.L2 ^ 7) ^ 2 ≤ 1 / S.L2 * 1e-90 := by
      have h0 : 0 ≤ 1 / S.L2 ^ 7 := by positivity
      have h1 : 1 / S.L2 ^ 7 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
        linarith
      nlinarith
    have hq : 1 / (100 * S.L2) = 1 / S.L2 * (1 / 100) := by field_simp
    have hq1 : (0:ℝ) < 1 / S.L2 := by positivity
    have hq2 : 1 / (8 * S.L2) = 1 / S.L2 * (1 / 8) := by field_simp
    rw [hq] at hε1
    rw [hq2]
    nlinarith


/-! ### the margin `mE` for the multiplicative bound: no window -/

lemma hC_eq' : hc0 = 1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7) := rfl

/-- `γ̄ R*(B_x) ≤ 1` at the witness, for `B_x ∈ [𝔏₂⁻³, 1]`: `γ̄ ≤ 18 h²`, `R* ≤ 6144 (6160 𝔡₁ + 6144 𝔏₂³)`, `h² 𝔡₁ ≤ 𝔏₂⁻⁷`, `h ≤ 𝔏₂⁻⁷`. -/
lemma gM_le (Bx : ℝ) (hlo : 1 / S.L2 ^ 3 ≤ Bx) :
    (Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx)))) ≤ 1 := by
  have hh := S.sched.hC_pos
  have hs := h_small
  obtain ⟨-, -, -, h36, -⟩ := Tests.exp_three_mul_scale_bounds hc0 hh.le (by
    have := Real.log_two_gt_d9; linarith)
  have hd1 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
  have hL2 := L2_huge
  have hL2p : 0 < S.L2 := S.L2_pos
  have hBpos : 0 < Bx := lt_of_lt_of_le (by positivity) hlo
  have hg : (Real.exp (3 * hc0) - 1) ^ 2 / 2 ≤ 18 * hc0 ^ 2 := by nlinarith
  have hlog : Real.log (4 / (1 / 1536 * Bx)) ≤ 6144 * S.L2 ^ 3 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 4 / (1 / 1536 * Bx) by positivity)
    have h2 : 4 / (1 / 1536 * Bx) ≤ 6144 * S.L2 ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 ≤ S.L2 ^ 3 * Bx := by
        have := mul_le_mul_of_nonneg_left hlo (pow_pos hL2p 3).le
        have e : S.L2 ^ 3 * (1 / S.L2 ^ 3) = 1 := by field_simp
        linarith
      nlinarith
    linarith
  have hmax : max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) ≤ 6160 * S.d1 + 6144 * S.L2 ^ 3 := by
    refine max_le (by positivity) ?_
    nlinarith
  have hmax0 : 0 ≤ max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) := le_max_left _ _
  have hu : 1 / S.L2 ^ 7 ≤ 1 / 10 ^ 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
    linarith
  have hsd := h_sq_d1
  have hh7 := h_L2
  have hhh : hc0 ^ 2 * S.L2 ^ 3 ≤ 1 / S.L2 ^ 7 := by
    have h1 : hc0 ^ 2 ≤ (1 / S.L2 ^ 7) ^ 2 := pow_le_pow_left₀ hh.le hh7 2
    have h2 : (1 / S.L2 ^ 7) ^ 2 * S.L2 ^ 3 = 1 / S.L2 ^ 11 := by field_simp
    have h3 : 1 / S.L2 ^ 11 ≤ 1 / S.L2 ^ 7 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc hc0 ^ 2 * S.L2 ^ 3 ≤ (1 / S.L2 ^ 7) ^ 2 * S.L2 ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / S.L2 ^ 7 := by rw [h2]; exact h3
  have hR : 4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) ≤
      6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3) := by
    have : 4 / (1 / 1536 : ℝ) = 6144 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  have h1 : (Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx)))) ≤
      (18 * hc0 ^ 2) * (6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3)) :=
    mul_le_mul hg hR (by positivity) (by positivity)
  refine h1.trans ?_
  have e : (18 * hc0 ^ 2) * (6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3)) =
      18 * 6144 * 6160 * (hc0 ^ 2 * S.d1) + 18 * 6144 * 6144 * (hc0 ^ 2 * S.L2 ^ 3) := by ring
  rw [e]
  have h2 : 18 * 6144 * 6160 * (hc0 ^ 2 * S.d1) ≤ 18 * 6144 * 6160 * (1 / S.L2 ^ 7) :=
    mul_le_mul_of_nonneg_left hsd (by norm_num)
  have h3 : 18 * 6144 * 6144 * (hc0 ^ 2 * S.L2 ^ 3) ≤ 18 * 6144 * 6144 * (1 / S.L2 ^ 7) :=
    mul_le_mul_of_nonneg_left hhh (by norm_num)
  have h4 : (18 * 6144 * 6160 + 18 * 6144 * 6144 : ℝ) * (1 / 10 ^ 100) ≤ 1 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 18 * 6144 * 6160 + 18 * 6144 * 6144)]

lemma cEFM_eq (Bx ε : ℝ) : compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε =
    Real.exp ε * (Real.exp ((Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) * Bx + Bx) := by
  show compEulerFamilyBoundMult (1 / 32) (16 * S.d1) hc0 Bx ε = _
  unfold compEulerFamilyBoundMult klEulerMultBound klEulerRstar
  rw [fme32, fmc32]

/-- **`mE` for the multiplicative bound at the committed schedule, with no window condition**: for `B_x ∈ [𝔏₂⁻³, 1]` and `ε ∈ [0, 1]`,
`B' = compEulerFamilyBoundMult ≤ 12`, and the margin of `DirKLExactCompMult` holds. -/
theorem mEmult_witness (Bx ε : ℝ) (hlo : 1 / S.L2 ^ 3 ≤ Bx) (hBx1 : Bx ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    3 * max 1 (4 * compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) +
      (Real.sqrt (compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) +
        3 * max 1 (4 * compEulerFamilyBoundMult klSm.κ klSm.K0 hc0 Bx ε) * (6 * hc0 * S.Ec hc0) + S.Ec hc0) ^ 2 ≤
        Pc.κmom * Pc.L / 20 := by
  have hL := S.L2_pos
  have hL2 := L2_huge
  have hBpos : 0 < Bx := lt_of_lt_of_le (by positivity) hlo
  have hg := gM_le Bx hlo
  have hexpg : Real.exp ((Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) ≤ 3 := by
    have h1 := Real.exp_le_exp.mpr hg
    have := Real.exp_one_lt_d9; linarith
  have hexpe : Real.exp ε ≤ 3 := by
    have h1 := Real.exp_le_exp.mpr hε1
    have := Real.exp_one_lt_d9; linarith
  have hexp0 := Real.exp_pos ε
  have hexpg0 := Real.exp_pos ((Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx)))))
  rw [cEFM_eq]
  set X := Real.exp ((Real.exp (3 * hc0) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) with hX
  have hinner : X * Bx + Bx ≤ 4 := by nlinarith
  have hinner0 : 0 ≤ X * Bx + Bx := by positivity
  have hB : Real.exp ε * (X * Bx + Bx) ≤ 12 := by nlinarith
  have hB0 : 0 ≤ Real.exp ε * (X * Bx + Bx) := by positivity
  set B' := Real.exp ε * (X * Bx + Bx) with hB'
  have hmax : max 1 (4 * B') ≤ 1 + 4 * B' := max_le (by linarith) (by linarith)
  have hmax1 : 1 ≤ max 1 (4 * B') := le_max_left _ _
  have hP : 3 * max 1 (4 * B') ≤ 3 + 12 * B' := by linarith
  have hP' : max 1 (4 * B') ≤ 49 := by linarith
  have hh := S.sched.hC_pos
  have hEc0 := S.Ec_nonneg hc0
  have hxE : hc0 * S.Ec hc0 ≤ 1 / S.L2 ^ 7 := le_trans (mul_le_mul_of_nonneg_left Ec_le_epsN' hh.le) hx_le
  have hu : 1 / S.L2 ^ 7 ≤ 1 / 10 ^ 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
    linarith
  have hb : 3 * max 1 (4 * B') * (6 * hc0 * S.Ec hc0) ≤ 1 := by
    have e : 3 * max 1 (4 * B') * (6 * hc0 * S.Ec hc0) = 18 * max 1 (4 * B') * (hc0 * S.Ec hc0) := by ring
    rw [e]
    have h1 : 18 * max 1 (4 * B') ≤ 18 * 49 := by linarith
    have h2 : 18 * max 1 (4 * B') * (hc0 * S.Ec hc0) ≤ 18 * 49 * (hc0 * S.Ec hc0) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 18 * 49 * (hc0 * S.Ec hc0) ≤ 18 * 49 * (1 / 10 ^ 100) :=
      mul_le_mul_of_nonneg_left (hxE.trans hu) (by norm_num)
    have h4 : (18 * 49 : ℝ) * (1 / 10 ^ 100) ≤ 1 := by norm_num
    linarith
  have hsq0 := Real.sqrt_nonneg B'
  have hsq4 : Real.sqrt B' ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hE2 := Ec_sq_le_tol
  have htol3 : (10:ℝ) ^ 100 ≤ S.tol hc0 :=
    (hL2.trans (pow_ge_self S.L2 (by linarith) 3 (by norm_num))).trans tol_ge
  have hEt : S.Ec hc0 ^ 2 ≤ S.tol hc0 * (1 / 10 ^ 100) := by
    refine hE2.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num)
      (hL2.trans (pow_ge_self S.L2 (by linarith) 3 (by norm_num)))) (S.tol_pos hc0).le
  have hY : (Real.sqrt B' + 3 * max 1 (4 * B') * (6 * hc0 * S.Ec hc0) + S.Ec hc0) ^ 2 ≤
      2 * 25 + 2 * S.Ec hc0 ^ 2 := by
    have h0 : 0 ≤ Real.sqrt B' + 3 * max 1 (4 * B') * (6 * hc0 * S.Ec hc0) + S.Ec hc0 := by positivity
    have h1 : Real.sqrt B' + 3 * max 1 (4 * B') * (6 * hc0 * S.Ec hc0) + S.Ec hc0 ≤ 5 + S.Ec hc0 := by
      linarith
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine h2.trans ?_
    nlinarith [sq_nonneg (5 - S.Ec hc0)]
  have hκ : Pc.κmom * Pc.L / 20 = S.tol hc0 / 80 := by
    show S.X.κ * S.tol hc0 / 20 = _
    rw [hκ4]; ring
  rw [hκ]
  have hc : (2 * 25 : ℝ) + 2 * (S.tol hc0 * (1 / 10 ^ 100)) + (3 + 12 * 12) ≤ S.tol hc0 / 80 := by
    nlinarith
  nlinarith

/-- the completeness theorem at the committed schedule with the multiplicative exact-score comparison data, `B_x ∈ [𝔏₂⁻³, 1]`, `ε ∈ [0, 1/(100 𝔏₂)]`, no window condition -/
theorem wit_completeness_compTransfer_mult (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) (Bx ε : ℝ)
    (hlo : 1 / S.L2 ^ 3 ≤ Bx) (hBx1 : Bx ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / (100 * S.L2)) :
    (dirApproxV3KLCoarsePotential Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 q.1
      (dirApproxV3KLToSeeds q.2) sc).accepted = true := by
  have hL := S.L2_pos
  have hBpos : 0 < Bx := lt_of_lt_of_le (by positivity) hlo
  have hεle : ε ≤ 1 := by
    have : 1 / (100 * S.L2) ≤ 1 := by
      have := L2_huge
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  exact dirKLAsm_completeness_exp_of_exact_derived_wide_mult S P0 (Channel.outputLaw P0 s) s sc compBoundsX
    (inputsSmall s) S2_hF_le_hC le_rfl q (good_univ_sm (by norm_num) s q) (rej0_sm (1 / 10400) s q) (rejKL0c _ s q)
    (XwM s q Bx ε hBpos hBx1 hε0 hε1 (mEmult_witness Bx ε hlo hBx1 hε0 hεle)) (fun kk pp => rfl) (le_of_eq rfl)
    (wit_wide s hc0 q.1)

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small.EulerMult
