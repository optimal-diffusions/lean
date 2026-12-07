import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagGuards
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxSideKappa
import SqrtDiffusion.Parameters.DirApproxSideScales

/-!
# Propagation: the scalar guards `DirKLPropagGuards` under `eq:schedule`

`docs/implementation/T5-v3-propagation.md`.  For `S : DirApproxSchedData` with critical factor `κ ≤ 1/64` (`dirSideKappaMax`) and `κ_mix ≤ 1`, on a
coarse interval `h_f ≤ h ≤ h_c`, with `E_c = S.Ec h`, `ε_n = S.epsN h`, `c_ρ = S.cρ`, the guards hold at the shift exponent `c = 1/10400`
(at most the exponent `k.c_f` of the localization of the computed points), anchor radius `R = 10 √𝔡₂`:

* `hM` is `dirSide_margins_scalar` (`3 L_g + M'² ≤ 3 L_h`; binds `176 κ < 3`);
* `hKLm` is `k₀ ≤ j₀` (hypothesis) with the Euler transfer bound `transfer_le`/`jc_le`: `j₀ + transfer ≤ 2/𝔏₂`;
* the shift guards: `r R ≤ 360 𝔏₂⁻⁴` (with `R = 10√𝔡₂`; `36` bounds `r√𝔡₂`) `≪ eulerTiltCommonRadius (1/10400) ≥ 1/(2.4·10⁷)`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters

theorem eulerTiltCommonRadius_tenthousand_ge : (1 / 24000000 : ℝ) ≤ eulerTiltCommonRadius (1 / 10400) := by
  unfold eulerTiltCommonRadius
  refine le_min (by norm_num) (le_min (by norm_num) ?_)
  have h : (768 : ℝ) / 24000000 ≤ Real.sqrt (1 / 10400) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem dirKLPropagGuards_of_schedule (S : DirApproxSchedData) {h : ℝ} (hh : 0 < h) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1) (hEcn : S.Ec h ≤ S.epsN h)
    (k : DirKLConsts) (kl : DirKLKLParams) (hk0 : kl.k0 (schedParams S h) h ≤ S.j0 h)
    (hcf : 1 / 10400 ≤ k.cf) {N : ℕ} (hN : N + 1 = S.J) :
    DirKLPropagGuards (N := N) S h k kl S.cρ (S.Ec h) (S.epsN h) (10 * Real.sqrt S.d2) (1 / 10400) := by
  have hL2 := S.L2_ge_side
  have hL2pos : 0 < S.L2 := by linarith
  have hNJ : ((N + 1 : ℕ) : ℝ) = (S.J : ℝ) := by exact_mod_cast hN
  have ht := S.tol_ge_ten_thousand hh hlo hhi
  have htpos : 0 < S.tol h := by linarith
  have hκ0 := S.X.κ_pos
  have hEc0 := S.Ec_nonneg h
  have hεn0 := S.epsN_nonneg h
  have hr : dirKLPropagR S h N S.cρ (S.epsN h) =
      (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsN h := by
    unfold dirKLPropagR; rw [hNJ]
  have hQ0 : 0 ≤ 6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 := by
    have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
    positivity
  have hεa : S.epsN h ≤ S.epsAllow h := le_max_right _ _
  have hr_le : dirKLPropagR S h N S.cρ (S.epsN h) ≤
      (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left hεa (by positivity)
  have hr0 : 0 ≤ dirKLPropagR S h N S.cρ (S.epsN h) := by rw [hr]; positivity
  have hd2 : 1 ≤ Real.sqrt S.d2 := by
    have h1 := S.sched.common.one_lt_d1
    refine Real.one_le_sqrt.mpr ?_
    rw [S.d2_eq]; nlinarith
  -- r √𝔡₂ ≤ 36 / 𝔏₂⁴
  have hrR0 : dirKLPropagR S h N S.cρ (S.epsN h) * Real.sqrt S.d2 ≤ 36 / S.L2 ^ 4 := by
    have hQ := S.Qc_le hlo hhi
    have hR := S.h_eps_R_le hh hlo hhi
    have hR0 : 0 ≤ h * S.epsAllow h * Real.sqrt S.d2 := by
      have := S.epsAllow_nonneg h
      positivity
    calc dirKLPropagR S h N S.cρ (S.epsN h) * Real.sqrt S.d2
        ≤ ((6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * h * S.epsAllow h) * Real.sqrt S.d2 :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (6 + 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2) * (h * S.epsAllow h * Real.sqrt S.d2) := by ring
      _ ≤ (36 * S.L2) * (1 / S.L2 ^ 5) := mul_le_mul hQ hR hR0 (by positivity)
      _ = 36 / S.L2 ^ 4 := by field_simp
  have hL24 : (418560 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
  have htiny : 360 / S.L2 ^ 4 ≤ 1 / 24000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (360 * 24000000 : ℝ) ≤ 418560 ^ 4 := by norm_num
    nlinarith
  have hr_small : dirKLPropagR S h N S.cρ (S.epsN h) ≤ 36 / S.L2 ^ 4 := by
    refine le_trans ?_ hrR0
    nlinarith
  -- the margins
  have hε40 : 40 * S.epsN h ≤ Real.sqrt (S.tol h) :=
    (mul_le_mul_of_nonneg_left hεa (by norm_num)).trans (S.forty_epsAllow_le hhi)
  have hAr : 20 * (3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N S.cρ (S.epsN h)) ≤
      Real.sqrt (S.tol h) := by
    have := S.rDom_aux (Lacc := 44 * (S.X.κ * S.tol h)) hh hlo hhi hκ le_rfl
    refine le_trans ?_ this
    have h3 : 0 ≤ 3 * max 1 (44 * (S.X.κ * S.tol h)) := by
      have := le_max_left 1 (44 * (S.X.κ * S.tol h)); positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le h3) (by norm_num)
  have hmar := dirSide_margins_scalar (κ := S.X.κ) (L := S.tol h) (Lacc := 44 * (S.X.κ * S.tol h))
    (B := 11 * (S.X.κ * S.tol h)) (ε := S.epsN h) (r := dirKLPropagR S h N S.cρ (S.epsN h)) (h := h)
    (Lcs := 3 * (S.X.κ * S.tol h)) hκ0 hκ ht le_rfl le_rfl (by positivity) le_rfl hεn0 hε40 hh.le
    (by
      rw [hr]
      have h1 : 0 ≤ 10 * S.X.Cstar * Real.exp S.cρ * (S.J : ℝ) ^ 2 := by
        have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
        positivity
      nlinarith [mul_nonneg hh.le hεn0, mul_nonneg h1 (mul_nonneg hh.le hεn0)]) hAr
  refine ⟨by norm_num, hcf, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (10 * Real.sqrt S.d2) ^ 2 = 100 * S.d2 := by
      rw [mul_pow, Real.sq_sqrt S.d2_pos.le]; norm_num
    rw [this, S.d2_eq]
    have := S.d1_pos
    nlinarith
  · have : (10 * Real.sqrt S.d2) ^ 2 = 100 * S.d2 := by
      rw [mul_pow, Real.sq_sqrt S.d2_pos.le]; norm_num
    rw [this, S.d2_eq]
    have hd1 : 104 ≤ S.d1 := by
      have h := S.sched.retainedCal_n0_add_L1_le_d1
      have hn := S.sched.n0_pos
      have := S.L1_ge
      linarith
    have hlog : Real.log (4 / (1 / 10400)) ≤ 41599 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / (1 / 10400) by norm_num)
      norm_num at this ⊢
      linarith
    nlinarith
  · have h10 : dirKLPropagR S h N S.cρ (S.epsN h) * (10 * Real.sqrt S.d2) ≤ 360 / S.L2 ^ 4 := by
      calc _ = 10 * (dirKLPropagR S h N S.cρ (S.epsN h) * Real.sqrt S.d2) := by ring
        _ ≤ 10 * (36 / S.L2 ^ 4) := mul_le_mul_of_nonneg_left hrR0 (by norm_num)
        _ = 360 / S.L2 ^ 4 := by ring
    refine le_min ?_ (h10.trans (htiny.trans eulerTiltCommonRadius_tenthousand_ge))
    refine h10.trans (htiny.trans ?_)
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  · have h1 : dirKLPropagR S h N S.cρ (S.epsN h) ≤ 1 / 24000000 := by
      refine hr_small.trans (le_trans ?_ htiny)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [div_div_eq_mul_div, div_one]
    nlinarith
  · have hm := hmar.2.2.2.1
    have hmono : (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + S.Ec h) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N S.cρ (S.epsN h)) ^ 2 ≤
        (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + S.epsN h) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N S.cρ (S.epsN h)) ^ 2 := by
      refine pow_le_pow_left₀ ?_ ?_ 2
      · have h3 : 0 ≤ 3 * max 1 (44 * (S.X.κ * S.tol h)) := by
          have := le_max_left 1 (44 * (S.X.κ * S.tol h)); positivity
        have := Real.sqrt_nonneg (11 * (S.X.κ * S.tol h))
        positivity
      · linarith
    linarith
  · -- the forward KL bound
    set L := S.tol h with hLdef
    set E := S.Ec h with hEdef
    have hjc := S.jc_le hκmix hh hlo hhi
    have hEL : E ≤ Real.sqrt L := by
      have : E ≤ S.epsN h := hEcn
      have h40 := hε40
      have := Real.sqrt_nonneg L
      linarith
    have hBL : Real.sqrt (11 * (S.X.κ * L)) ≤ Real.sqrt L := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hsL := Real.sqrt_nonneg L
    have hhE : 0 ≤ h * E * Real.sqrt L := by positivity
    have h1 : 6 * h * E * (2 * (Real.sqrt (11 * (S.X.κ * L)) + E)) ≤ 54 * h * E * Real.sqrt L := by
      have : 0 ≤ h * E := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hBL hEL) this]
    have hmaxL : max 1 (44 * (S.X.κ * L)) ≤ L := max_le (by linarith) (by nlinarith)
    have h2 : 3 * max 1 (44 * (S.X.κ * L)) * (6 * h * E) ^ 2 ≤ 108 * L * (h * E) ^ 2 := by
      have : 0 ≤ (h * E) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hmaxL this]
    have hk := hk0
    linarith

end SqrtDiffusion.Algorithm.DirectApprox
