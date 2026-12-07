import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSmallWitness
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsFinal

/-! # Consistency witness of the certified-set bundle `DirKLRowCerts` / `DirKLCertSet` (Dirac prior, committed small witness)

`docs/implementation/T5-v3-dom-wire-cls.md`.  The scalar lemmas below (margins, trace budgets, displacement constants at the schedule `S2`, `h = hc0`) are those of the reviewer's
scratch witness for `dirKL_probGood_compl_le_wired_derived` (`reviewDomWire/DomWireWitness.lean`), reproduced here because they were not in the repository; they hold
with **no window** in `𝔡₁`, `n₀`.  New here: the record `ExpG.RhoGood` for the Dirac prior (`rhoGood0`), the certified sets `DirKLRowCerts` / `DirKLCertSet` with `T_m = univ`,
and the instantiation of `dirKL_probGood_compl_le_wired_rows` and `dirKL_probGood_compl_le_wired_cert`, in which the comparison domination is *derived*
(`dirKL_hnom_of_rows`: Euler points and round-0 nodes from `R0Start`, the other classes from `rhoJ_comparison_domination`) with the absolute constants
`e`, `e^{3/2}`, `e^{1+624C(2)(C_0+1)^4}`, not supplied as the trivial constant `1`.  The Dirac prior makes every flag set empty: this shows joint satisfiability of the hypotheses
(in particular the compatibility of the constants `C_d`), **not** the content of `RhoGood` or of the retention for a non-trivial prior.  A non-Dirac witness is not provided. -/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

namespace Cls

lemma nodal0 {J : ℕ} (hJ : 2 ≤ J) (s h u : ℝ) :
    directCoarseNodalIntegral hJ s h (fun _ _ => (0 : E)) u = 0 := by
  simp [directCoarseNodalIntegral, piecewisePrimitive, directCoarsePanelPrimitive, integratedLobatto]

lemma picard0' {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : E) (k : ℕ) :
    directCoarsePicard hJ s h z (0 : E) (fun _ _ => (0 : E)) k = fun _ => z := by
  induction k with
  | zero => funext u; simp [directCoarsePicard, directEulerCurve]
  | succ k ih =>
    funext u
    have hs : directCoarseSamples hJ s h (0 : E) (fun _ _ => (0 : E)) (directCoarsePicard hJ s h z (0 : E) (fun _ _ => (0 : E)) k)
        = fun _ _ => 0 := by
      funext i j; simp [directCoarseSamples, directCenteredField]
    simp only [directCoarsePicard, directCoarseUpdate]
    rw [hs, nodal0]
    simp [directEulerCurve]

lemma canonPicard0 {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (k : ℕ) (u : ℝ) (z : E) :
    canonicalCoarsePicard P0 hJ s h k u z = z := by
  unfold canonicalCoarsePicard
  rw [mean0']
  exact congrFun (picard0' hJ s h z k) u

lemma euler0 (s τ : ℝ) (z : E) : Posterior.eulerMap P0 s τ z = z := by
  unfold Posterior.eulerMap; simp [mean0]

lemma potential0 (cρ : ℝ) [RhoJ.RhoJOK (schedParams S hc0).J cρ] (s : ℝ) (z : E) (kk : Fin (schedParams S hc0).K)
    (pt : Posterior.HullIndex (schedParams S hc0).J) (hKJ : (schedParams S hc0).K ≤ (schedParams S hc0).J) :
    RhoJ.coarsePotentialPoint cρ (schedParams_two_le_J S hc0) P0 s hc0 (schedParams S hc0).Cstar z
      (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) = z := by
  rw [RhoJ.coarsePotentialPoint_source]
  have hv : coarsePotentialValues (schedParams_two_le_J S hc0) P0 s hc0 z ⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩ = fun _ _ => 0 := by
    rw [coarsePotentialValues_source]
    funext i j
    simp [directCoarseSamples, directCenteredField, mean0']
  have hc : coarseCoefficient (schedParams_two_le_J S hc0) (fun (_ _ : Fin (schedParams S hc0).J) => (0 : E)) = fun _ _ => 0 := by
    funext i r
    simp [coarseCoefficient, lobattoChebyshevCoefficient]
  unfold Posterior.hullAuxPoint
  simp [hv, hc, mean0]

instance rhoJOK_S : SqrtDiffusion.RhoJ.RhoJOK (schedParams S hc0).J S.A.cRho where
  c_pos := S.A.cRho_pos
  c_le_three := by
    have : S.A.cRho = 1 := rfl
    rw [this]; norm_num
  c_le_J := by
    have h1 := hcρJ0
    have := hNJ'
    show S.A.cRho ≤ (S.J : ℝ) / 20
    rw [this]; simpa using h1
  J_pos := S.sched.common.J_pos

lemma memLp_P0 : MemLp (id : E → E) 2 P0 := by
  have : (id : E → E) =ᵐ[P0] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_dirac_iff (by simp)]
    rfl
  exact (memLp_const (0 : E)).ae_eq this.symm

lemma dom_id {T : E → E} (hT : T = id) (s t : ℝ) :
    ((Channel.outputLaw P0 s).restrict univ).map T ≤ ENNReal.ofReal 1 • Channel.outputLaw P0 t := by
  rw [Measure.restrict_univ, hT, Measure.map_id, out0, out0, ENNReal.ofReal_one, one_smul]

/-! ### scalar bounds at the schedule `S2` -/

lemma hu_le : hc0 * S.epsN hc0 ≤ 1 / S.L2 ^ 7 := by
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

lemma hu_nonneg : 0 ≤ hc0 * S.epsN hc0 := by
  have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity

lemma hu_sq : (hc0 * S.epsN hc0) ^ 2 = S.prec hc0 / S.L2 ^ 6 := by
  rw [yE2, aC]
  have hL := S.L2_pos
  have hd1 := S.d1_pos
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  rw [hd2]
  field_simp

lemma L1_le_L2 : S.L1 ≤ S.L2 := by
  have h8 := S.L1_pow_eight_le_L2
  have hx := S.L1_ge
  have : S.L1 ≤ S.L1 ^ 8 := by
    calc S.L1 = S.L1 ^ 1 := (pow_one _).symm
      _ ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma J_sq_le : (S.J : ℝ) ^ 4 ≤ 16 * S.L2 := by
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have h4 : (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := pow_le_pow_left₀ hJ0 hJ2 4
  calc (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := h4
    _ = 16 * S.L1 ^ 8 := by ring
    _ ≤ 16 * S.L2 := by linarith

lemma a_pos' : 0 < S.prec hc0 := S.prec_pos hc0

/-- The margin of `lem:gaussian-query` from `d_Δ ≤ 966 J² h ε_n` and `R_β² ≤ 2.6·10⁶ d₁`. -/
lemma margin_core {dΔ Rβ : ℝ} (hd0 : 0 ≤ dΔ) (hd : dΔ ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0))
    (hR0 : 0 ≤ Rβ) (hR : Rβ ^ 2 ≤ 3e6 * S.d1) :
    (dΔ / Real.sqrt (S.prec hc0) + Real.sqrt (S.prec hc0) * Rβ) ^ 2 ≤ 1 / S.L1 := by
  have ha := a_pos'
  have hL1 := S.L1_pos
  have hL2 := S.L2_pos
  have hL2h := L2_huge
  have hL12 := L1_le_L2
  have hu0 := hu_nonneg
  have hJ4 := J_sq_le
  have hd1 := S.d1_pos
  have hF1 := aL1d2_small
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have hx := hu_sq
  have hxx : 0 ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by positivity
  have hdd : dΔ ^ 2 ≤ (966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have e1 : (966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0)) ^ 2 = 966 ^ 2 * (S.J : ℝ) ^ 4 * (hc0 * S.epsN hc0) ^ 2 := by ring
  rw [e1, hx] at hdd
  refine dirKL_margin_of_parts (a := S.prec hc0) (L := S.L1) (c := 1) ha hL1 ?_ ?_
  · -- L1 dΔ² ≤ a/4
    have h1 : 966 ^ 2 * (S.J : ℝ) ^ 4 * (S.prec hc0 / S.L2 ^ 6) ≤ 966 ^ 2 * (16 * S.L2) * (S.prec hc0 / S.L2 ^ 6) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ4 (by positivity)) (by positivity)
    have h2 : 966 ^ 2 * (16 * S.L2) * (S.prec hc0 / S.L2 ^ 6) = 966 ^ 2 * 16 * S.prec hc0 / S.L2 ^ 5 := by
      field_simp
    have h3 : S.L1 * (966 ^ 2 * 16 * S.prec hc0 / S.L2 ^ 5) ≤ S.prec hc0 * (1 / 4) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h5 : (4 : ℝ) * 966 ^ 2 * 16 * S.L1 ≤ S.L2 ^ 5 := by
        have h6 : (10 : ℝ) ^ 100 ≤ S.L2 := L2_huge
        have h8 : (4 : ℝ) * 966 ^ 2 * 16 ≤ S.L2 ^ 4 := by
          have h9 : S.L2 ≤ S.L2 ^ 4 := pow_ge_self _ (by linarith) 4 (by norm_num)
          have : (4 : ℝ) * 966 ^ 2 * 16 ≤ 10 ^ 100 := by norm_num
          linarith
        calc (4 : ℝ) * 966 ^ 2 * 16 * S.L1 ≤ S.L2 ^ 4 * S.L2 :=
              mul_le_mul h8 hL12 hL1.le (by positivity)
          _ = S.L2 ^ 5 := by ring
      nlinarith [mul_pos ha hL1]
    calc S.L1 * dΔ ^ 2 ≤ S.L1 * (966 ^ 2 * (S.J : ℝ) ^ 4 * (S.prec hc0 / S.L2 ^ 6)) :=
          mul_le_mul_of_nonneg_left hdd hL1.le
      _ ≤ S.L1 * (966 ^ 2 * 16 * S.prec hc0 / S.L2 ^ 5) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hL1.le
      _ ≤ S.prec hc0 * (1 / 4) := h3
  · -- L1 a Rβ² ≤ 1/4
    have h1 : S.L1 * S.prec hc0 * Rβ ^ 2 ≤ S.L1 * S.prec hc0 * (3e6 * S.d1) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    have h2 : S.L1 * S.prec hc0 * (3e6 * S.d1) = 3e6 * (S.prec hc0 * S.L1 * S.d2) / S.L2 := by
      rw [hd2]; field_simp
    have h3 : 3e6 * (S.prec hc0 * S.L1 * S.d2) / S.L2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hL2]
      nlinarith
    linarith

lemma Rbeta_sq {Ec' : ℝ} (hE0 : 0 ≤ Ec') (hE : Ec' ^ 2 ≤ S.d1) {e3 : ℝ} (he3 : 0 ≤ e3) (he3' : e3 ≤ 2) :
    (e3 * Ec' + 385 * Real.sqrt (17 * S.d1)) ^ 2 ≤ 3e6 * S.d1 := by
  have hd1 := S.d1_pos
  have hs : Real.sqrt (17 * S.d1) ^ 2 = 17 * S.d1 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (17 * S.d1)
  have hEs : Ec' ≤ Real.sqrt S.d1 := by
    rw [show Ec' = Real.sqrt (Ec' ^ 2) from (Real.sqrt_sq hE0).symm]
    exact Real.sqrt_le_sqrt hE
  have hq : Real.sqrt (17 * S.d1) = Real.sqrt 17 * Real.sqrt S.d1 := Real.sqrt_mul (by norm_num) _
  have h17 : Real.sqrt 17 ≤ 4.2 := by
    rw [show (4.2:ℝ) = Real.sqrt (4.2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsd : Real.sqrt S.d1 ^ 2 = S.d1 := Real.sq_sqrt hd1.le
  have hsd0 := Real.sqrt_nonneg S.d1
  have : e3 * Ec' + 385 * Real.sqrt (17 * S.d1) ≤ 1700 * Real.sqrt S.d1 := by
    rw [hq]
    have h1 : e3 * Ec' ≤ 2 * Real.sqrt S.d1 := mul_le_mul he3' hEs hE0 (by norm_num)
    have h2 : 385 * (Real.sqrt 17 * Real.sqrt S.d1) ≤ 385 * (4.2 * Real.sqrt S.d1) := by gcongr
    nlinarith
  have h0 : 0 ≤ e3 * Ec' + 385 * Real.sqrt (17 * S.d1) := by positivity
  calc (e3 * Ec' + 385 * Real.sqrt (17 * S.d1)) ^ 2 ≤ (1700 * Real.sqrt S.d1) ^ 2 := pow_le_pow_left₀ h0 this 2
    _ = 1700 ^ 2 * S.d1 := by rw [mul_pow, hsd]
    _ ≤ 3e6 * S.d1 := by nlinarith


lemma Ec_le_epsN' : S.Ec hc0 ≤ S.epsN hc0 := S.Ec_le_epsN compBoundsX.Kest_ge le_rfl

lemma Da_le' : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * hc0 * S.epsN hc0 ≤
    966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by
  have hC32 : S.X.Cstar = 32 := rfl
  have hcr : S.A.cRho = 1 := rfl
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
  have hJ2 : (1:ℝ) ≤ (S.J : ℝ) ^ 2 := one_le_pow₀ hJ
  have hx : 0 ≤ hc0 * S.epsN hc0 := hu_nonneg
  rw [hC32, hcr]
  have hfac : 6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2 ≤ 966 * (S.J : ℝ) ^ 2 := by nlinarith
  calc (6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2) * hc0 * S.epsN hc0
      = (6 + 10 * 32 * Real.exp 1 * (S.J : ℝ) ^ 2) * (hc0 * S.epsN hc0) := by ring
    _ ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := mul_le_mul_of_nonneg_right hfac hx

lemma Da_half : 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) ≤ 1 / 2 := by
  have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
  have hJ2 : (S.J : ℝ) ^ 2 ≤ (S.J : ℝ) ^ 4 := pow_le_pow_right₀ hJ (by norm_num)
  have hJ4 := J_sq_le
  have hu := hu_le
  have hL2h := L2_huge
  have hL2 := S.L2_pos
  have hu0 := hu_nonneg
  have h1 : 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) ≤ 966 * (16 * S.L2) * (1 / S.L2 ^ 7) := by
    apply mul_le_mul (by nlinarith) hu hu0 (by positivity)
  have h2 : 966 * (16 * S.L2) * (1 / S.L2 ^ 7) = 15456 / S.L2 ^ 6 := by field_simp; norm_num
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h9 : S.L2 ≤ S.L2 ^ 6 := pow_ge_self _ (by linarith) 6 (by norm_num)
  nlinarith

lemma six_h_eps_le : (56 / 3 : ℝ) * hc0 * S.epsN hc0 ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by
  have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
  have hJ2 : (1:ℝ) ≤ (S.J : ℝ) ^ 2 := one_le_pow₀ hJ
  have hu0 := hu_nonneg
  calc (56 / 3 : ℝ) * hc0 * S.epsN hc0 = (56 / 3) * (hc0 * S.epsN hc0) := by ring
    _ ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by nlinarith

lemma euler_d_le : (Real.exp (3 * hc0) - 1) * S.Ec hc0 ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by
  have hh := S.sched.hC_pos
  obtain ⟨-, -, h6, -, -⟩ := Tests.exp_three_mul_scale_bounds hc0 hh.le (S.three_h_le_log_two S2_hF_le_hC le_rfl)
  have hE := Ec_le_epsN'
  have hE0 := S.Ec_nonneg hc0
  have hJ : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; have := S.L1_ge; linarith
  have hJ2 : (1:ℝ) ≤ (S.J : ℝ) ^ 2 := one_le_pow₀ hJ
  have hu0 := hu_nonneg
  have h1 : (Real.exp (3 * hc0) - 1) * S.Ec hc0 ≤ (6 * hc0) * S.epsN hc0 :=
    mul_le_mul h6 hE hE0 (by positivity)
  calc (Real.exp (3 * hc0) - 1) * S.Ec hc0 ≤ (6 * hc0) * S.epsN hc0 := h1
    _ = 6 * (hc0 * S.epsN hc0) := by ring
    _ ≤ 966 * (S.J : ℝ) ^ 2 * (hc0 * S.epsN hc0) := by nlinarith

lemma Ec_sq_d1 : S.Ec hc0 ^ 2 ≤ S.d1 := Ec_sq_le_d1

lemma exp3h_le_two : Real.exp (3 * hc0) ≤ 2 := by
  have hh := S.sched.hC_pos
  obtain ⟨-, h2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds hc0 hh.le (S.three_h_le_log_two S2_hF_le_hC le_rfl)
  exact h2

lemma exp3h_ge_one : 1 ≤ Real.exp (3 * hc0) := by
  have hh := S.sched.hC_pos
  obtain ⟨h1, -, -, -, -⟩ := Tests.exp_three_mul_scale_bounds hc0 hh.le (S.three_h_le_log_two S2_hF_le_hC le_rfl)
  exact h1

/-! ### margins and constants for the instantiation (`L = 𝔏₁`, `c = 1`, `C_d = e²`) -/

lemma hmarginSm (s : ℝ) (e : DirApproxV3KLEval (schedParams S hc0)) (he : e.1 ≠ .cache) :
    ((dirKLRetConsts (schedParams S hc0) hc0 (kSm (1/10400)) (S.Ec hc0) S.d1
        (dirKLDlate (schedParams S hc0) hc0 NN S.A.cRho (S.epsN hc0)) e).1 / Real.sqrt (schedParams S hc0).a +
      Real.sqrt (schedParams S hc0).a *
        (dirKLRetConsts (schedParams S hc0) hc0 (kSm (1/10400)) (S.Ec hc0) S.d1
          (dirKLDlate (schedParams S hc0) hc0 NN S.A.cRho (S.epsN hc0)) e).2.1) ^ 2 ≤ 1 / S.L1 := by
  have hE0 := S.Ec_nonneg hc0
  have hE2 := Ec_sq_d1
  have hRb := Rbeta_sq hE0 hE2 (e3 := Real.exp (3 * hc0)) (Real.exp_pos _).le exp3h_le_two
  have hRb0 : 0 ≤ Real.exp (3 * hc0) * S.Ec hc0 + 385 * Real.sqrt (17 * S.d1) := by positivity
  have hNJ : ((NN + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ']
  obtain ⟨σ, i⟩ := e
  have ha : (schedParams S hc0).a = S.prec hc0 := rfl
  cases σ with
  | cache => exact absurd rfl he
  | startCov =>
    simp only [dirKLRetConsts, ha]
    have hap := a_pos'
    have hd2 := S.d2_pos
    have hF1 := aL1d2_small
    have hR : (kSm (1/10400)).R = Real.sqrt S.d2 := rfl
    rw [hR]
    have hs : Real.sqrt (S.prec hc0) * Real.sqrt S.d2 = Real.sqrt (S.prec hc0 * S.d2) := (Real.sqrt_mul hap.le _).symm
    rw [zero_div, zero_add, hs, Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ S.L1_pos]
    nlinarith
  | eulerCov l =>
    simp only [dirKLRetConsts, ha]
    exact margin_core (mul_nonneg (by have := exp3h_ge_one; linarith) hE0) euler_d_le hRb0 hRb
  | node kk i' j =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    exact margin_core (by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity)
      (by have := six_h_eps_le; linarith) hRb0 hRb
  | auxCov kk p =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    have hDa := Da_le'
    rw [hNJ]
    have hC32 : (schedParams S hc0).Cstar = S.X.Cstar := rfl
    rw [hC32]
    exact margin_core (by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; have := S.X.Cstar_ge; positivity)
      hDa hRb0 hRb
  | validation i' j =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    exact margin_core (by have := S.sched.hC_pos; have := S.epsN_nonneg hc0; positivity)
      (by have := six_h_eps_le; linarith) hRb0 hRb

lemma trace_small : (schedParams S hc0).a * (16 * S.d1 / (kSm (1/10400)).cf) ≤ 1 ∧
    (schedParams S hc0).a * ((kSm (1/10400)).Ks / (kSm (1/10400)).cs) ≤ 1 := by
  have hap := a_pos'
  have hd2 := S.d2_pos
  have hF1 := aL1d2_small
  have hL1 := S.L1_ge
  have hL2h := L2_huge
  have hd1 := S.d1_pos
  have hd2' : S.d2 = S.L2 * S.d1 := rfl
  have h1 : S.prec hc0 * S.d1 ≤ 1 / 1000000 := by
    have h0 : 0 ≤ S.prec hc0 * S.d1 := by positivity
    have e1 : S.prec hc0 * S.d2 = (S.prec hc0 * S.d1) * S.L2 := by rw [hd2']; ring
    have h8 : S.prec hc0 * S.d2 ≤ 1 / 8 := by nlinarith
    rw [e1] at h8
    by_contra hcon
    push Not at hcon
    have : (1 / 1000000 : ℝ) * 10 ^ 100 ≤ (S.prec hc0 * S.d1) * S.L2 := by
      apply mul_le_mul hcon.le hL2h (by positivity) h0
    have h9 : (1 / 8 : ℝ) < (1 / 1000000 : ℝ) * 10 ^ 100 := by norm_num
    linarith
  constructor
  · show S.prec hc0 * (16 * S.d1 / (1 / 10400)) ≤ 1
    have : 16 * S.d1 / (1 / 10400 : ℝ) = 166400 * S.d1 := by field_simp; norm_num
    rw [this]; nlinarith
  · show S.prec hc0 * (16 * S.d1 / (1 / 32)) ≤ 1
    have : 16 * S.d1 / (1 / 32 : ℝ) = 512 * S.d1 := by field_simp; norm_num
    rw [this]; nlinarith

section Final
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)

noncomputable abbrev Aw (s : ℝ) := inputsSmall s

theorem chainW (s : ℝ) :
    DirKLChain (N := NN) (1 / 10400) S.L2 S.d1 hc0 S.A.cRho Pc (kSm (1 / 10400)) (knSm ((1 / 10400) / 90)) (S.Ec hc0)
      (S.epsN hc0) klSm :=
  dirKLGood_chain_of_expInputs S P0 (Channel.outputLaw P0 s) s sc (inputsSmall s) S2_hF_le_hC le_rfl

theorem dispW (s : ℝ) :
    DirKLDispHyp (N := NN) (1 / 10400) S.L2 S.d1 hc0 Pc (knSm ((1 / 10400) / 90)) (S.Ec hc0) (S.epsN hc0)
      (inputsSmall s).Rs := by
  have hh : 0 < hc0 := S.sched.hC_pos
  obtain ⟨ht, hΔ, -⟩ := dirKL_startupMarginsExp S P0 (Channel.outputLaw P0 s) s sc (inputsSmall s) hh le_rfl
  rw [hNJ'] at ht hΔ
  exact
    { hEcn := Ec_le_epsN'
      hh2 := (inputsSmall s).hh2
      hd1 := S.sched.common.one_lt_d1.le
      ht := ht
      hΔ := hΔ
      hK1 := (inputsSmall s).hK1
      hR := (inputsSmall s).hRs
      hKR := (inputsSmall s).hKR
      hradius := (inputsSmall s).hradius
      hD := (inputsSmall s).hD
      hDq := (inputsSmall s).hDq
      hκL := (inputsSmall s).hκL }

lemma h_small_w : 12 * hc0 ≤ 1 / 4 := by
  have := hκL0
  have h1 : (1:ℝ) ≤ max 1 (632 * (12 * S.tol hc0)) := le_max_left _ _
  have := S.sched.hC_pos
  nlinarith

lemma hδ_parts (s : ℝ) :
    (Real.exp (3 * hc0) - 1) * S.Ec hc0 +
        2 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2 * hc0 *
          dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) ≤ 1 / 4 := by
  have C := chainW s
  have h1 := C.hδ
  have h2 := dirKLGood_delta_le_quarter C.p
  linarith

lemma hδnodeW (s : ℝ) :
    56 / 3 * hc0 * S.epsN hc0 + 4 * dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) * hc0 +
      (Real.exp (3 * hc0) - 1) * S.Ec hc0 ≤ 1 := by
  have C := chainW s
  have hB := dirKLGood_dataBound_nonneg C (S.Ec_nonneg hc0)
  have h1 := hδ_parts s
  have h6 := six_h_eps_le
  have h7 := Da_half
  have hh := S.sched.hC_pos
  have hC : 32 ≤ Pc.Cstar := C.hC
  have hcr : 0 ≤ S.A.cRho := C.hc0
  have he1 : 1 ≤ Real.exp S.A.cRho := Real.one_le_exp hcr
  have hN0 : (1 : ℝ) ≤ ((NN + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hN1 : (1 : ℝ) ≤ ((NN + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hN0
  have hBh : 0 ≤ dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) * hc0 := by positivity
  have h4 : 4 * dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) * hc0 ≤
      2 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2 * hc0 *
          dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) := by
    have hk : 4 ≤ 2 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2 := by
      have : 2 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2 ≥ 2 * 32 * 1 * 1 := by gcongr
      linarith
    nlinarith
  have hE0 : 0 ≤ (Real.exp (3 * hc0) - 1) * S.Ec hc0 := by
    have := exp3h_ge_one; have := S.Ec_nonneg hc0; nlinarith
  linarith

lemma hδauxW (s : ℝ) :
    (6 + 10 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2) * hc0 * S.epsN hc0 +
      2 * Pc.Cstar * Real.exp S.A.cRho * ((NN + 1 : ℕ) : ℝ) ^ 2 * hc0 *
        dirWireDataBound NN S.L2 Pc.L (S.Ec hc0) (S.epsN hc0) + (Real.exp (3 * hc0) - 1) * S.Ec hc0 ≤ 1 := by
  have h1 := hδ_parts s
  have hNJ : ((NN + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ']
  have h2 := Da_le'
  have h3 := Da_half
  have hC : Pc.Cstar = S.X.Cstar := rfl
  rw [hNJ, hC] at h1 ⊢
  linarith

end Final



/-! ### The comparison constants, and the record `RhoGood` for the Dirac prior -/

lemma hexp_sm (e : DirApproxV3KLEval (schedParams S hc0)) (he : e.1 ≠ .cache) :
    Real.exp (1 + 1 / (2 * S.L1) +
      (dirKLRetConsts (schedParams S hc0) hc0 (kSm (1/10400)) (S.Ec hc0) S.d1
        (dirKLDlate (schedParams S hc0) hc0 NN S.A.cRho (S.epsN hc0)) e).2.2 / 2) ≤ Real.exp 2 := by
  obtain ⟨σ, i⟩ := e
  obtain ⟨h1, h2⟩ := trace_small
  have hL1 := S.L1_ge
  have hh : 1 / (2 * S.L1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  cases σ with
  | cache => exact absurd rfl he
  | startCov => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | eulerCov l => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | node kk i' j => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | auxCov kk p => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | validation i' j => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)

lemma C0_le (e : DirApproxV3KLEval (schedParams S hc0)) :
    dirKLC0 (schedParams S hc0) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e ≤
      dirKLCandConst S := by
  have h1 := exp_one_le_dirKLCandConst S
  have h2 := exp_three_halves_le_dirKLCandConst S
  have h0 : 1 ≤ dirKLCandConst S := le_trans (Real.one_le_exp (by norm_num)) h1
  obtain ⟨σ, i⟩ := e
  cases σ <;> simp [dirKLC0, h0, h1, h2]

lemma hCdom_cls (e : DirApproxV3KLEval (schedParams S hc0)) (he : e.1 ≠ .cache) :
    dirKLC0 (schedParams S hc0) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
      Real.exp (1 + 1 / (2 * S.L1) +
      (dirKLRetConsts (schedParams S hc0) hc0 (kSm (1/10400)) (S.Ec hc0) S.d1
        (dirKLDlate (schedParams S hc0) hc0 NN S.A.cRho (S.epsN hc0)) e).2.2 / 2) ≤
      dirKLCandConst S * Real.exp 2 :=
  mul_le_mul (C0_le e) (hexp_sm e he) (Real.exp_pos _).le
    (le_trans (by norm_num) (le_trans (Real.one_le_exp (by norm_num)) (exp_one_le_dirKLCandConst S)))

lemma frob_cov0 (s : ℝ) (z : E) : Real.sqrt (frobeniusSq (channelCovarianceMatrix P0 s z)) = 0 := by
  rw [cov0, frob0]; simp

lemma hprior0 : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂P0) ≠ ∞ := by
  rw [lintegral_dirac' _ (by fun_prop)]; simp

instance rhoJOK_SJ : SqrtDiffusion.RhoJ.RhoJOK S.J S.A.cRho := rhoJOK_S

lemma rhoGood0 (s : ℝ) (z : E) (m : ℕ) :
    SqrtDiffusion.RhoJ.ExpG.RhoGood (1 / 10400) S.A.cRho P0 S.sched.common.two_le_J s hc0 S.X.Cstar (1 / S.L2 ^ 2)
      (S.tol hc0) S.L2 S.d1 z m := by
  have hd1 := S.d1_pos
  have hL := S.tol_pos hc0
  have hD : 0 ≤ 16 * S.d1 := by positivity
  have hm0 : ∀ (u : ℝ) (x : E), Channel.posteriorMean P0 u x = 0 := mean0
  refine ⟨expmom0 _ _ _ _ hD, expmom0 _ _ _ _ hD, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [frob_cov0]; linarith
  · rw [frob_cov0]; linarith
  · unfold Tests.testedMeanOffset Tests.testedBaseMean
    simp [hm0]
    exact hL.le
  · simp only [post0]
    rw [InformationTheory.klDiv_self]
    exact bot_le
  · intro k _ a
    refine ⟨?_, expmom0 _ _ _ _ hD⟩
    unfold SqrtDiffusion.RhoJ.AuxMomentCert
    have tbc0 : ∀ (v : ℝ) (x : E), Tests.testedBaseCovariance P0 s v x = 0 := by
      intro v x
      unfold Tests.testedBaseCovariance
      rw [cov0]; ext i j; simp
    have tmo0 : ∀ (v : ℝ) (x : E), Tests.testedMeanOffset P0 s v z x = 0 := by
      intro v x
      unfold Tests.testedMeanOffset Tests.testedBaseMean
      simp [hm0]
    have h3 : 0 ≤ 3 * S.tol hc0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (Tests.testedSecondMomentMatrix_certificates P0 s _ z _).2.2 ?_
      rw [tbc0, tmo0]; simpa [Posterior.frobeniusSq] using h3
    · rw [tbc0]; simpa [Posterior.frobeniusSq] using h3
    · rw [tmo0]; simpa using h3

/-- The certified sets by rows of the Dirac witness: `T_m = univ`. -/
noncomputable def rowCerts0 (s : ℝ) : DirKLRowCerts S hc0 S.A.cRho P0 s (1 / 10400) where
  set := fun _ => univ
  meas := fun _ => MeasurableSet.univ
  good := fun m _ z _ => rhoGood0 s z m
  theta_lo := by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num
  theta_hi := by norm_num

/-- The single certified set of the Dirac witness: `S₀ = univ`. -/
noncomputable def certSet0 (s : ℝ) : DirKLCertSet S hc0 S.A.cRho P0 s (1 / 10400) where
  set := univ
  meas := MeasurableSet.univ
  good := fun z _ => rhoGood0 s z S.J
  theta_lo := by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num
  theta_hi := by norm_num
  start_sub := fun _ _ _ => mem_univ _

lemma hd_wit (s : ℝ) :
    Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) (Real.exp (-2 * s)) (P0.support) ≤ S.data.dstar := by
  have h1 := intdim_le_card' (d := Fintype.card (Fin S.data.d)) (by simpa using S.data.two_le_d.trans' (by norm_num))
    (Real.exp (-2 * s)) P0.support
  refine h1.trans (le_of_eq ?_)
  simp [S, S2, dataB]

lemma hCd1_wit : 1 ≤ dirKLCandConst S * Real.exp 2 := by
  have h0 : 1 ≤ dirKLCandConst S := le_trans (Real.one_le_exp (by norm_num)) (exp_one_le_dirKLCandConst S)
  have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  nlinarith

/-- **`dirKL_probGood_compl_le_wired_rows` instantiated at the committed small witness** (Dirac prior, `S2`, `h = hc0`, `ϑ = 1/10400`, `L = 𝔏₁`, `c = 1`,
`C_d = C_{cand} e²`, certified sets `T_m = univ`): the comparison domination is derived with the absolute constants, the retention clause is `mem_univ`. -/
theorem wit_wired_rows (s : ℝ) :
    ∃ B : ℝ≥0∞, (Channel.outputLaw P0 s).prod (dirApproxV3KLSeedLaw Pc (Fin S.data.d))
        ((dirKLAsmGood P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc (kSm (1 / 10400))
          (knSm ((1 / 10400) / 90)) (knSm ((1 / 10400) / 90)) (S.Ec hc0) klSm)ᶜ ∩
          dirKLAcc Pc (schedParams_two_le_J S hc0) s hc0 sc) ≤ B := by
  have hKJ : (schedParams S hc0).K ≤ (schedParams S hc0).J := le_rfl
  have hh6 : hc0 ≤ 1 / 6 := by
    have := h_small_w
    linarith
  refine ⟨_, dirKL_probGood_compl_le_wired_rows (ι := Fin S.data.d) S (h := hc0) S2_hF_le_hC le_rfl
    (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) (Channel.outputLaw P0 s) P0 sc sc_meas s
    (kSm (1 / 10400)) (knSm ((1 / 10400) / 90)) (knSm ((1 / 10400) / 90)) (S.Ec hc0) klSm
    (wit_incl_small (1 / 10400) (by norm_num) (by norm_num) hcf_10400 s) le_rfl
    (δ := Real.exp (-2 * s)) (dstar := S.data.dstar) (p := S.L1) (Real.exp_pos _) (by simp) (hd_wit s)
    (by have := S.data.one_le_dstar; linarith) (by have := S.L1_pos; positivity) rfl rfl
    (kSm_guards_start _) (momGuardsSm (by norm_num) (by norm_num)) (gn_guards_sm (cn_ge (by norm_num)) (cn_le (by norm_num)))
    (gn_guards_sm (cn_ge (by norm_num)) (cn_le (by norm_num))) klSm_guards rfl rfl rfl hEcK0
    (inputsSmall s).fail.umax (inputsSmall s).fail.εsc (inputsSmall s).fail.hass (inputsSmall s).fail.hu
    (Cd := dirKLCandConst S * Real.exp 2) hCd1_wit
    S.L1 1 1 0 0 (1 / S.L1) S.L1_pos one_pos zero_le_one le_rfl le_rfl (by have := S.L1_pos; positivity) rfl
    (fun _ => id) (fun _ => measurable_id)
    (hyp0 s _ _ _ _ _ _ _ _ _ le_rfl zero_le_one S.L1_pos le_rfl le_rfl)
    (numSmall (1 / 10400) (by norm_num) (by norm_num) hcf_10400 s) (by show (0:ℝ) < 1 / 10400; norm_num)
    (S.Ec_nonneg hc0) (hN := dirKL_hN_exp S P0 (Channel.outputLaw P0 s) s sc (inputsSmall s))
    (chainW s) (dispW s) hKJ hh6 hprior0 (rowCerts0 s) (fun _ _ _ _ => mem_univ _)
    (hδnodeW s) (hδauxW s) (hmarginSm s) hCdom_cls⟩

/-- **`dirKL_probGood_compl_le_wired_cert` instantiated at the committed small witness** (one certified set `S₀ = univ`; the retention is derived from the start-certificate
containment). -/
theorem wit_wired_cert (s : ℝ) :
    ∃ B : ℝ≥0∞, (Channel.outputLaw P0 s).prod (dirApproxV3KLSeedLaw Pc (Fin S.data.d))
        ((dirKLAsmGood P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc (kSm (1 / 10400))
          (knSm ((1 / 10400) / 90)) (knSm ((1 / 10400) / 90)) (S.Ec hc0) klSm)ᶜ ∩
          dirKLAcc Pc (schedParams_two_le_J S hc0) s hc0 sc) ≤ B := by
  have hKJ : (schedParams S hc0).K ≤ (schedParams S hc0).J := le_rfl
  have hh6 : hc0 ≤ 1 / 6 := by
    have := h_small_w
    linarith
  refine ⟨_, dirKL_probGood_compl_le_wired_cert (ι := Fin S.data.d) S (h := hc0) S2_hF_le_hC le_rfl
    (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) (Channel.outputLaw P0 s) P0 sc sc_meas s
    (kSm (1 / 10400)) (knSm ((1 / 10400) / 90)) (knSm ((1 / 10400) / 90)) (S.Ec hc0) klSm
    (wit_incl_small (1 / 10400) (by norm_num) (by norm_num) hcf_10400 s) le_rfl
    (δ := Real.exp (-2 * s)) (dstar := S.data.dstar) (p := S.L1) (Real.exp_pos _) (by simp) (hd_wit s)
    (by have := S.data.one_le_dstar; linarith) (by have := S.L1_pos; positivity) rfl rfl
    (kSm_guards_start _) (momGuardsSm (by norm_num) (by norm_num)) (gn_guards_sm (cn_ge (by norm_num)) (cn_le (by norm_num)))
    (gn_guards_sm (cn_ge (by norm_num)) (cn_le (by norm_num))) klSm_guards rfl rfl rfl hEcK0
    (inputsSmall s).fail.umax (inputsSmall s).fail.εsc (inputsSmall s).fail.hass (inputsSmall s).fail.hu
    (Cd := dirKLCandConst S * Real.exp 2) hCd1_wit
    S.L1 1 1 0 0 (1 / S.L1) S.L1_pos one_pos zero_le_one le_rfl le_rfl (by have := S.L1_pos; positivity) rfl
    (fun _ => id) (fun _ => measurable_id)
    (hyp0 s _ _ _ _ _ _ _ _ _ le_rfl zero_le_one S.L1_pos le_rfl le_rfl)
    (numSmall (1 / 10400) (by norm_num) (by norm_num) hcf_10400 s) (by show (0:ℝ) < 1 / 10400; norm_num)
    (S.Ec_nonneg hc0) (hN := dirKL_hN_exp S P0 (Channel.outputLaw P0 s) s sc (inputsSmall s))
    (chainW s) (dispW s) hKJ hh6 hprior0 (certSet0 s)
    (hδnodeW s) (hδauxW s) (hmarginSm s) hCdom_cls⟩

/-! ### A non-Dirac prior at the last coarse scale: the certified set of `lem:last-coarse-acceptance` is non-empty and carries `RhoGood`

`DirKLCertSet.ofLastCoarse` is defined for every prior (its field `good` is proved, not assumed).  For the two-point prior `P2 = (δ₀ + δ_b)/2` (`‖b‖ = 1/2`) and `S2`,
`s = 0`, the set `{z | PosteriorExpMoment P2 s z (1/32) (16 d₁)}` contains `z = 0`, so `RhoGood` (covariance, mean displacement, forward KL and exponential moment at the Euler
look-ahead point; the auxiliary certificates of every row) holds at a point for a non-Dirac prior.  This is a consistency check of the record `RhoGood` and of the
last coarse construction only: the full chain (`inputsSmall`, `ScoreErrorAssumption`, `KLScoreHyp`) is not instantiated for `P2`. -/

lemma expMoment_bounded {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsupp : ∀ᵐ y ∂prior, ‖y‖ ≤ ρ) (u : ℝ) (hu : Real.exp u * ρ ≤ 1) (x : EuclideanSpace ℝ ι)
    (hx : ‖x‖ ≤ 1) {D : ℝ} (hD : 1 / 4 ≤ D) : PosteriorExpMoment prior u x (1 / 32) D := by
  have hsp : ∀ᵐ y ∂(Channel.posterior prior u x), ‖y‖ ≤ ρ :=
    (Channel.posterior_absolutelyContinuous prior u x).ae_le hsupp
  have hm : ‖Channel.posteriorMean prior u x‖ ≤ Real.exp u * ρ := by
    rw [Channel.posteriorMean_eq_smul_integral, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const hsp |>.trans (by simp)) (Real.exp_pos u).le
  have hb : ∀ᵐ y ∂(Channel.posterior prior u x), channelExpMomentStatistic prior u x y ≤ 8 := by
    filter_upwards [hsp] with y hy
    have hy1 : ‖Real.exp u • y‖ ≤ Real.exp u * ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
      exact mul_le_mul_of_nonneg_left hy (Real.exp_pos u).le
    have hU : ‖Channel.posteriorFluctuation prior u x y‖ ≤ 2 := by
      unfold Channel.posteriorFluctuation
      calc ‖Real.exp u • y - Channel.posteriorMean prior u x‖ ≤ ‖Real.exp u • y‖ + ‖Channel.posteriorMean prior u x‖ :=
            norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hr : ‖x - Channel.posteriorMean prior u x‖ ≤ 2 := by
      calc ‖x - Channel.posteriorMean prior u x‖ ≤ ‖x‖ + ‖Channel.posteriorMean prior u x‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    unfold channelExpMomentStatistic eulerTiltStatistic
    have h1 := abs_real_inner_le_norm (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)
    have h0 := norm_nonneg (Channel.posteriorFluctuation prior u x y)
    have h0' := norm_nonneg (x - Channel.posteriorMean prior u x)
    nlinarith [mul_le_mul hr hU h0 (by norm_num : (0:ℝ) ≤ 2)]
  have hmeas : Measurable (fun y => Real.exp ((1 / 32) * channelExpMomentStatistic prior u x y)) := by
    unfold channelExpMomentStatistic eulerTiltStatistic Channel.posteriorFluctuation
    fun_prop
  have hbd : ∀ᵐ y ∂(Channel.posterior prior u x), Real.exp ((1 / 32) * channelExpMomentStatistic prior u x y) ≤ Real.exp (1 / 4) := by
    filter_upwards [hb] with y hy
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const (Real.exp (1 / 4))) hmeas.aestronglyMeasurable ?_
    filter_upwards [hbd] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hy
  · calc ∫ y, Real.exp ((1 / 32) * channelExpMomentStatistic prior u x y) ∂Channel.posterior prior u x
        ≤ ∫ _, Real.exp (1 / 4) ∂Channel.posterior prior u x := by
          refine integral_mono_ae ?_ (integrable_const _) hbd
          refine Integrable.mono' (integrable_const (Real.exp (1 / 4))) hmeas.aestronglyMeasurable ?_
          filter_upwards [hbd] with y hy
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hy
      _ = Real.exp (1 / 4) := by simp
      _ ≤ Real.exp D := Real.exp_le_exp.mpr hD

/-- The point `b = (1/2) e₀` of the two-point prior. -/
noncomputable def bpt : E := EuclideanSpace.single ⟨0, by have := S.data.two_le_d; omega⟩ (1 / 2 : ℝ)

/-- The two-point prior `(δ₀ + δ_b)/2`. -/
noncomputable def P2 : Measure E := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : E) + Measure.dirac bpt)

instance : IsProbabilityMeasure P2 := by
  refine ⟨?_⟩
  simp only [P2, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

lemma bpt_norm : ‖bpt‖ = 1 / 2 := by
  unfold bpt
  rw [PiLp.norm_single]
  norm_num

lemma P2_supp : ∀ᵐ y ∂P2, ‖y‖ ≤ 1 / 2 := by
  unfold P2
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
    simp
  · rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
    simp [bpt_norm]

lemma P2_not_dirac : P2 ≠ Measure.dirac (0 : E) := by
  intro h
  have hb : bpt ≠ 0 := by
    intro h'
    have := bpt_norm
    rw [h'] at this
    simp at this
  have h0 : P2 {bpt} = Measure.dirac (0 : E) {bpt} := by rw [h]
  have e1 : Measure.dirac (0 : E) {bpt} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.indicator, hb.symm]
  have e2 : P2 {bpt} = 2⁻¹ := by
    simp only [P2, Measure.smul_apply, Measure.add_apply, smul_eq_mul, e1, zero_add]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [e1, e2] at h0
  simp at h0

/-- **A non-Dirac prior at the last coarse scale**: for the two-point prior `P2`, `S2`, the last coarse step size `h = h_f` and `s = 0`, the certified set of
`lem:last-coarse-acceptance` (`DirKLCertSet.ofLastCoarse`) contains `z = 0`; hence `RhoGood` (at the exponent `1/10400`) holds at a point, for every row. -/
theorem wit_twoPoint_rhoGood :
    P2 ≠ Measure.dirac (0 : E) ∧
      ∃ z : E, ∀ m : ℕ, m ≤ S.J →
        SqrtDiffusion.RhoJ.ExpG.RhoGood SqrtDiffusion.RhoJ.ExpG.lastExp S.A.cRho P2 S.sched.common.two_le_J 0 S.hF S.X.Cstar
          (1 / S.L2 ^ 2) (S.tol S.hF) S.L2 S.d1 z m := by
  refine ⟨P2_not_dirac, 0, ?_⟩
  have hF := S.sched.hF_pos
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hstart : PosteriorExpMoment P2 0 (0 : E) (1 / 32) (16 * S.d1) :=
    expMoment_bounded P2 (ρ := 1 / 2) (by norm_num) P2_supp 0 (by norm_num) 0 (by simp) (by linarith)
  exact lastCoarse_rhoGood_exp_gen S S.A.cRho rfl rfl le_rfl S2_hF_le_hC (by linarith) P2 0 0 hstart

end Cls

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
