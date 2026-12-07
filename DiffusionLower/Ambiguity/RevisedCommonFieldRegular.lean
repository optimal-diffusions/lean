import DiffusionLower.Ambiguity.RevisedCommonField
import DiffusionLower.Smoothness.Kernel
import DiffusionLower.Model.RevisedPromises
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Literal joint smoothness and the uniform-in-d spatial cap (5.6). -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff BigOperators

namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ}

private theorem contDiffAt_finite_score {ι : Type*} [Fintype ι] (P : FiniteMixture ι d)
    {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => P.scoreField p.1 p.2) q := by
  have hDen : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => P.density p.1 p.2) q := by
    unfold FiniteMixture.density
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (contDiffAt_gaussianKernel_sub hq (P.atom i))
  have hW (i : ι) : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => P.posteriorWeight p.1 p.2 i) q :=
    (contDiffAt_const.mul (contDiffAt_gaussianKernel_sub hq (P.atom i))).div hDen (P.density_pos hq q.2).ne'
  have hMean : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => P.posteriorMean p.1 p.2) q := by
    unfold FiniteMixture.posteriorMean
    exact ContDiffAt.sum fun i _ => (hW i).smul contDiffAt_const
  have h := (contDiffAt_fst.inv hq.ne').smul (hMean.sub contDiffAt_snd)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
  have hp' : (0:ℝ) < p.1 := hp
  rw [FiniteMixture.scoreField,ite_eq_left hp']
  rfl

theorem smooth_twoAtomCommonField (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsSmoothField d (twoAtomCommonField hd hβ hβ1) := by
  intro q hq
  have hq' : (0:ℝ) < q.1 := hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hχ : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => Dense.cutoff (p.1/blendTime d β)) q :=
    Dense.contDiff_cutoff.contDiffAt.comp q (contDiffAt_fst.div_const _)
  have hproj : ContDiffAt ℝ ∞ (axis hd) q.2 :=
    contDiffAt_piLp_apply (p:=2) (i:=(⟨0,hd⟩ : Fin d))
  have hAxis : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => axis hd p.2) q :=
    hproj.comp q contDiffAt_snd
  have hD : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => reconstruct (anchor d β) (axis hd p.2)) q :=
    (contDiff_reconstruct _).contDiffAt.comp q hAxis
  have hL : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => line hd (reconstruct (anchor d β) (axis hd p.2))) q := by
    have hEq : (fun p : ℝ × Euc d => line hd (reconstruct (anchor d β) (axis hd p.2))) =
        fun p : ℝ × Euc d => reconstruct (anchor d β) (axis hd p.2) • line hd 1 :=
      funext (fun _ => line_eq_smul hd _)
    rw [hEq]
    exact hD.smul contDiffAt_const
  have hR : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => reconstructField hd (anchor d β) p.1 p.2) q :=
    (contDiffAt_fst.inv hq'.ne').smul (hL.sub contDiffAt_snd)
  have hS := contDiffAt_finite_score (twoAtoms hd β (anchor d β) hβ hβ1) hq'
  exact ((contDiffAt_const.sub hχ).smul hR).add (hχ.smul hS)

theorem reconstructField_spatial (hd : 0 < d) {a₀ t M : ℝ} (ha : 0 < a₀) (ht : 0 < t)
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : Euc d) :
    ‖reconstructField hd a₀ t x-reconstructField hd a₀ t y‖ ≤
      ((2+2*M)/t)*‖x-y‖ := by
  unfold reconstructField
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    show line hd (reconstruct a₀ (axis hd x))-x-(line hd (reconstruct a₀ (axis hd y))-y) =
      (line hd (reconstruct a₀ (axis hd x))-line hd (reconstruct a₀ (axis hd y)))-(x-y) by abel]
  calc
    _ ≤ t⁻¹*(‖line hd (reconstruct a₀ (axis hd x))-line hd (reconstruct a₀ (axis hd y))‖+‖x-y‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹*((1+2*M)*‖x-y‖+‖x-y‖) := by
      rw [← line_sub,norm_line]
      have h := (reconstruct_spatial ha hM hχ (axis hd x) (axis hd y)).trans
        (mul_le_mul_of_nonneg_left (abs_axis_sub_le hd x y) (by positivity))
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem twoAtomCommonField_spatial (hd : 0 < d) {β t M : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1) (ht : 0 < t)
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : Euc d) :
    ‖twoAtomCommonField hd hβ.le hβ1 t x-twoAtomCommonField hd hβ.le hβ1 t y‖ ≤
      ((3+2*M)/t+262144*(β*oddsLog β^2)/(d:ℝ))*‖x-y‖ := by
  let b := anchor d β
  let T := blendTime d β
  let s := reconstructField hd b
  let P := twoAtoms hd β b hβ.le hβ1
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hb : 0 < b := by unfold b anchor radius; positivity
  have hT : 0 < T := blendTime_pos hd hβ hβcap
  have hRec := reconstructField_spatial hd hb ht hM hχ x y
  have hb2 : b^2 = (d:ℝ)/(4*β) := by
    unfold b anchor
    rw [div_pow,radius_sq hβ,div_div]
    ring
  have hExact : 4*b^2/T^2 = 262144*(β*oddsLog β^2)/(d:ℝ) := by
    dsimp [T,blendTime]
    change 4*b^2/(b^2/(128*oddsLog β))^2 = _
    have hℓ := oddsLog_ge_one hβ hβcap
    rw [hb2]
    field_simp [hdR.ne',hβ.ne',show oddsLog β ≠ 0 by linarith]
    ring
  by_cases hsmall : t ≤ T
  · have hsm : t ≤ blendTime d β := hsmall
    rw [field_eq_reconstruction hd hβ hβcap hβ1 hsm,field_eq_reconstruction hd hβ hβcap hβ1 hsm]
    apply hRec.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h1 : (2+2*M)/t ≤ (3+2*M)/t := div_le_div_of_nonneg_right (by linarith) ht.le
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have he := norm_sub_exactPhysicalScore_le P.prior (abs_nonneg b) ht
      (ae_norm_prior_le hd (a:=b) hβ.le hβ1) x y
    rw [abs_of_pos hb] at he
    have hterm : 4*b^2/t^2 ≤ 4*b^2/T^2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hT)
        (pow_le_pow_left₀ hT.le (le_of_not_ge hsmall) 2)
    let k := Dense.cutoff (t/T)
    have hk : 0 ≤ k ∧ k ≤ 1 := ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
    change ‖(1-k) • s t x+k • P.scoreField t x-((1-k) • s t y+k • P.scoreField t y)‖ ≤ _
    rw [P.scoreField_eq_exactScore ht,P.scoreField_eq_exactScore ht,
      show (1-k) • s t x+k • exactScore P.prior t x-((1-k) • s t y+k • exactScore P.prior t y) =
        (1-k) • (s t x-s t y)+k • (exactScore P.prior t x-exactScore P.prior t y) by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hk.2),abs_of_nonneg hk.1]
    have hkR : 1-k ≤ 1 := sub_le_self _ hk.1
    have ha := add_le_add
      (mul_le_of_le_one_left (norm_nonneg (s t x-s t y)) hkR)
      (mul_le_of_le_one_left (norm_nonneg (exactScore P.prior t x-exactScore P.prior t y)) hk.2)
    apply ha.trans
    have hb := add_le_add hRec he
    apply hb.trans
    rw [← hExact]
    have hh := mul_le_mul_of_nonneg_right hterm (norm_nonneg (x-y))
    have hCoeff : (2+2*M)/t + (t⁻¹+4*b^2/t^2) =
        (3+2*M)/t+4*b^2/t^2 := by ring
    rw [← add_mul,hCoeff]
    linarith only [hh]

/-- In the actual physical units the approximate-score cap is C/delta,
stronger than the d/delta cap, and remains valid under intrinsic dimension one. -/
theorem commonField_uniform_spatial (hd : 0 < d) {β δ M : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    SpatialLipschitzOn δ ((1048579+2*M)/δ) (twoAtomCommonField hd hβ.le hβ1) := by
  intro t ht x y
  have ht0 := hδ.trans_le ht
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : 262144*(β*oddsLog β^2)/(d:ℝ) ≤ 1048576 := by
    apply (div_le_iff₀ (show 0 < (d:ℝ) by positivity)).2
    have := beta_oddsLog_sq_le_four hβ hβcap
    linarith
  have h₁ : (3+2*M)/t ≤ (3+2*M)/δ :=
    div_le_div_of_nonneg_left (by positivity) hδ ht
  have hC : (1048576:ℝ) ≤ 1048576/δ := (le_div_iff₀ hδ).2 (by linarith)
  apply (twoAtomCommonField_spatial hd hβ hβcap hβ1 ht0 hM hχ x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show (1048579+2*M)/δ = (3+2*M)/δ+1048576/δ by ring]
  linarith only [h₂,h₁,hC]

end DiffusionLower.Ambiguity.Revised
