import SqrtDiffusion.ExpG.Algorithm.DirectApprox.RowInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.ScheduleInstance
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndLastSched

/-! # The exact-score comparison at the last coarse scale from the starting event only

`lastCoarse_rhoGood_exp`: for `S : DirApproxSchedData`, a last coarse interval `h_f ≤ h ≤ min{2 h_f, h_c}` and a
starting point with `PosteriorExpMoment prior s z (1/32) (16 d₁)`, the exponent-generic record
`ExpG.RhoGood (1/10400) … z m` holds for every `m ≤ J`: no `hmE`, `hmA` (the moments at the Euler look-ahead point and at
the auxiliary points are derived by the exponent-preserving forward lemma and Jensen scaling), and no `hdisp` (derived by the
prefix induction of the exponent-generic chain).  Composition with `ExpG.rhoJ_comparison_domination(_schedule)` is
exercised by the reviewer's witness (not a declaration here).  Besides the starting event it needs `S.X.cm = 1/32`, `S.X.Cm = 16`,
`S.hF ≤ h ≤ min(S.hC, 2 S.hF)` and an instance `[RhoJOK S.J cρ]`. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.RhoJ

/-- The exponent used for the chain at the last coarse scale. -/
def lastExp : ℝ := 1 / 10400

theorem lastExp_range : thetaLo ≤ lastExp ∧ lastExp ≤ 1 / 32 := by
  unfold thetaLo lastExp; constructor <;> norm_num

/-- `e^{3h} ≤ 1 + 1/2048` on the schedule. -/
theorem exp_three_h_le (S : DirApproxSchedData) {h : ℝ} (hhi : h ≤ S.hC) (hh : 0 < h) :
    Real.exp (3 * h) ≤ 1 + 1 / 2048 := by
  have hbig := S.L2_ge_big
  have hL2 := S.L2_pos
  have hh7 : h ≤ 1 / S.L2 ^ 7 := hhi.trans S.sched.retainedCal_hC_le_inv_L2_pow
  have h7 : (147460 : ℝ) ^ 7 ≤ S.L2 ^ 7 := pow_le_pow_left₀ (by norm_num) hbig 7
  have hpos : 0 < S.L2 ^ 7 := by positivity
  have h1 : 1 / S.L2 ^ 7 ≤ 1 / (147460 : ℝ) ^ 7 :=
    one_div_le_one_div_of_le (by positivity) h7
  have h2 : 1 / (147460 : ℝ) ^ 7 ≤ 1 / 100000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    norm_num
  have h3 : 3 * h ≤ 1 / 4096 := by linarith
  have := Posterior.exp_sub_one_le_two_mul (by linarith : 0 ≤ 3 * h) (by linarith : 3 * h ≤ 1)
  linarith

/-- **The record at the exponent `1/10400` from the starting event alone** (last coarse scale; no `hmE`, `hmA`, `hdisp`). -/
theorem lastCoarse_rhoGood_exp (S : DirApproxSchedData) (cρ : ℝ) [RhoJOK S.J cρ]
    (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    ∀ m : ℕ, m ≤ S.J →
      RhoGood lastExp cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1
        z m := by
  have hL2 := S.L2_pos
  obtain ⟨hε, hjeff⟩ := LastCoarse.euler_margins S hlo h2
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3e := exp_three_h_le S hhi hh
  have hδ1 : coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ 1 := by
    have hbig := S.L2_ge_big
    have h1 := LastCoarse.delta_sqrt_d1_le S hlo hhi h2
    have hd := S.d1_pos
    have hs : 1 ≤ Real.sqrt S.d1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (LastCoarse.hd1_one S)
    have hδ0 := (S.scale hlo hhi).delta_nonneg
    have h3 : 2 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : S.L2 ≤ S.L2 ^ 3 := LastCoarse.L2_pow_ge S 3 (by norm_num)
      linarith
    nlinarith
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  have p := CoarseTrajectoryScale.mk' (S.scale hlo hhi) lastExp_range.1 lastExp_range.2
  exact rhoGood_of_local_exp prior cρ S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z
    p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart (LastCoarse.hd1_one S) h3e
    (by exact instExp_le (LastCoarse.hd1_one S)) hδ1
    (LastCoarse.tau_margin S hcm hCm hlo h2) (LastCoarse.delta_margin S hcm hCm hlo hhi h2)
    (LastCoarse.num_margin S hcm hCm hlo hhi h2) hε hjeff

end SqrtDiffusion.RhoJ.ExpG
