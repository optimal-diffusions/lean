import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseWide
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCert

/-!
# `lem:last-coarse-acceptance`, narrow side: the hypotheses (iii) at scale `θ c` from the starting moment event alone

`docs/implementation/T5-v3-lastcoarse.md`.  The exact-score comparison hypotheses of `prop:predictor-certificate` (iii) hold at the last coarse scale with the **small** margins
`θ c L_h = κ L_h/8000`, `θ c/𝔏₂ = κ/(8000 𝔏₂)` (not only the `3 L_h`, `2/𝔏₂` of `RhoGood`):

* `LastCoarse.small_num_margin`: `D d₁ + (…)² ≤ κ L_h/8000`  (`D ≤ 𝔏₁`, `1/κ ≤ 𝔏₁`, `L_h ≥ 𝔏₂ d₁/2`, `𝔏₂ ≥ 1.2·10¹² 𝔏₁²`);
* `LastCoarse.small_kl_margin`: `1792 (…)² ≤ κ/(8000 𝔏₂)`  (`(…) ≤ 1280·36/𝔏₂⁵`);
* `RhoJ.ExpG.rhoGood_aux_displacement`: the displacement `‖Δ‖ ≤ δ = coarseTrajectoryDelta` of every exact auxiliary point from the Euler look-ahead point, from `RhoGood ϑ` at the
  rows before it (`ExpG` prefix induction);
* `approxMomTarget_exactCache_le_local`: `|A_{u,x}|_F ≤ D d₁ + (A·3h d₁^{3/2} + B δ d₁)²` at a point of the local ball (`lem:local-posterior`);
* `lastCoarse_exactComparison_small`: the four exact-score hypotheses of `dirKLPred_completeness_nodes` (starting covariance, second moments at the Euler look-ahead point and at
  every exact auxiliary point `dirKLExactAux`, forward KL) from the starting event.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.RhoJ

section Disp
variable {ι : Type*} [Fintype ι] {ϑ : ℝ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (cρ : ℝ) [RhoJOK J cρ]
variable (hJ : 2 ≤ J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι)

/-- **Displacement of every auxiliary point of the exact-score comparison from the Euler look-ahead point**, from the record `RhoGood ϑ` at all rows
(the exponent-generic prefix induction at the rows before the point). -/
theorem rhoGood_aux_displacement
    (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z J)
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (heps : 0 < eps) (hepsL : eps ≤ L) (k : Fin J) (a : HullIndex J) :
    ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
      (coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))‖ ≤ coarseTrajectoryDelta J b h L Cstar := by
  have hgk : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z k.val := hg.mono k.2.le
  have hfam := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z k.val hgk p h3 hC heps
    hepsL k.2.le
  exact coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val
    (hfam k.val le_rfl) k rfl a

end Disp

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Local

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`|A_{u,x}|_F` at a point of the local ball** (`lem:local-posterior`(b)), for the exact cache `m_s(z)`: at `x = z + (e^{3h} - 1) m_s(z) + Δ`, `‖Δ‖ ≤ δ`,
`|A_{u,x}|_F ≤ D d₁ + (A·3h d₁^{3/2} + B δ d₁)²`. -/
theorem approxMomTarget_exactCache_le_local (s h : ℝ) (z Δ : EuclideanSpace ℝ ι) {c C d1 δ : ℝ} (hc : 0 < c)
    (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 ≤ h) (hm : LocalMoments prior s z c C d1)
    (hτ : 3 * h ≤ fineLocalRadius c C / d1) (hΔδ : ‖Δ‖ ≤ δ)
    (hδ : δ ≤ fineLocalRadius c C / Real.sqrt d1) :
    Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
        (channelEulerPoint prior s (3 * h) z Δ) ≤
      fineLocalCovConstant c C * d1 + (fineLocalMeanTimeConstant c C * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant c C * δ * d1) ^ 2 := by
  obtain ⟨hcov, hoff⟩ := localPoint_certificate prior s h z Δ hc hC hd1 hh hm hτ hΔδ hδ
  have hv : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hbase := sqrt_frobeniusSq_testedBaseCovariance_le prior s _ hv (channelEulerPoint prior s (3 * h) z Δ)
  rw [Real.log_exp] at hbase
  have hcert := Tests.testedSecondMomentMatrix_certificates prior s (Real.exp (3 * h)) z
    (channelEulerPoint prior s (3 * h) z Δ)
  have hoff0 := norm_nonneg (Tests.testedMeanOffset prior s (Real.exp (3 * h)) z
    (channelEulerPoint prior s (3 * h) z Δ))
  have hsq : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (channelEulerPoint prior s (3 * h) z Δ)‖ ^ 2 ≤
      (fineLocalMeanTimeConstant c C * (3 * h) * (d1 * Real.sqrt d1) +
        fineLocalMeanSpaceConstant c C * δ * d1) ^ 2 := pow_le_pow_left₀ hoff0 hoff 2
  have e : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (channelEulerPoint prior s (3 * h) z Δ) =
      Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
        (channelEulerPoint prior s (3 * h) z Δ))) := rfl
  rw [e]
  have := hcert.2.2
  linarith

end Local

namespace LastCoarse
variable (S : DirApproxSchedData)

/-- The off-centre term of the local ball is at most `√d₁` at the last coarse scale. -/
theorem off_le_sqrt_d1 (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) :
    fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
      fineLocalMeanSpaceConstant (1 / 32) 16 *
        coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1 ≤ Real.sqrt S.d1 := by
  have hd := S.d1_pos
  have hs : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd
  have hss : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd.le
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hA : fineLocalMeanTimeConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locA_le; rwa [hcm, hCm] at this
  have hB : fineLocalMeanSpaceConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locB_le; rwa [hcm, hCm] at this
  have hL12 := S.L1_le_L2
  have hA0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 :=
    (fineLocalMeanTimeConstant_pos (by norm_num) (by norm_num)).le
  have hB0 : 0 ≤ fineLocalMeanSpaceConstant (1 / 32) 16 :=
    fineLocalMeanSpaceConstant_nonneg (by norm_num) (by norm_num)
  have hhd := h_d1_le_two S h2
  have hh := h_pos S hlo
  have hδ := delta_sqrt_d1_le S hlo hhi h2
  have hδ0 : 0 ≤ coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar := (S.scale hlo hhi).delta_nonneg
  set δ := coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar with hδdef
  have hoff1 : fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) ≤
      (1 / 4) * Real.sqrt S.d1 := by
    have e : fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) =
        3 * fineLocalMeanTimeConstant (1 / 32) 16 * (h * S.d1) * Real.sqrt S.d1 := by ring
    rw [e]
    have h1 : 3 * fineLocalMeanTimeConstant (1 / 32) 16 * (h * S.d1) ≤ 3 * S.L2 * (2 / S.L2 ^ 5) :=
      mul_le_mul (by linarith) hhd (by positivity) (by positivity)
    have h2' : 3 * S.L2 * (2 / S.L2 ^ 5) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (24 : ℝ) ≤ S.L2 ^ 4 := by
        have : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
        nlinarith [(by norm_num : (24 : ℝ) ≤ 147460 ^ 4)]
      have : 24 * S.L2 ≤ S.L2 ^ 4 * S.L2 := by nlinarith
      nlinarith [show S.L2 ^ 5 = S.L2 ^ 4 * S.L2 by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans h2') hs.le
  have hoff2 : fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 ≤ (1 / 4) * Real.sqrt S.d1 := by
    have e : fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 =
        fineLocalMeanSpaceConstant (1 / 32) 16 * (δ * Real.sqrt S.d1) * Real.sqrt S.d1 := by
      have : S.d1 = Real.sqrt S.d1 * Real.sqrt S.d1 := hss.symm
      calc _ = fineLocalMeanSpaceConstant (1 / 32) 16 * δ * (Real.sqrt S.d1 * Real.sqrt S.d1) := by
            rw [← this]
        _ = _ := by ring
    rw [e]
    have h1 : fineLocalMeanSpaceConstant (1 / 32) 16 * (δ * Real.sqrt S.d1) ≤ S.L2 * (2 / S.L2 ^ 3) :=
      mul_le_mul (by linarith) hδ (by positivity) hL2.le
    have h2' : S.L2 * (2 / S.L2 ^ 3) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6 : (6 : ℝ) ≤ S.L2 ^ 2 := by
        have : (147460 : ℝ) ^ 2 ≤ S.L2 ^ 2 := pow_le_pow_left₀ (by norm_num) hbig 2
        nlinarith [(by norm_num : (6 : ℝ) ≤ 147460 ^ 2)]
      nlinarith [show S.L2 ^ 3 = S.L2 ^ 2 * S.L2 by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans h2') hs.le
  linarith

/-- **The small second moment margin** `D d₁ + (…)² ≤ θ c L_h = κ L_h/8000` at the last coarse scale. -/
theorem small_num_margin (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) :
    fineLocalCovConstant (1 / 32) 16 * S.d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 *
          coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1) ^ 2 ≤ S.X.κ * S.tol h / 8000 := by
  have hd := S.d1_pos
  have hD : fineLocalCovConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locD_le; rwa [hcm, hCm] at this
  have hoff := off_le_sqrt_d1 S hcm hCm hlo hhi h2
  have hoff0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
      fineLocalMeanSpaceConstant (1 / 32) 16 *
        coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1 := by
    have hA0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 :=
      (fineLocalMeanTimeConstant_pos (by norm_num) (by norm_num)).le
    have hB0 : 0 ≤ fineLocalMeanSpaceConstant (1 / 32) 16 :=
      fineLocalMeanSpaceConstant_nonneg (by norm_num) (by norm_num)
    have hh := h_pos S hlo
    have hδ0 : 0 ≤ coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar := (S.scale hlo hhi).delta_nonneg
    positivity
  have hsq := pow_le_pow_left₀ hoff0 hoff 2
  have hsq' : (Real.sqrt S.d1) ^ 2 = S.d1 := Real.sq_sqrt hd.le
  have htol := tol_ge_half_d2 S hlo h2
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have hκ := inv_kappa_le S
  have hκ0 := S.X.κ_pos
  have hL1 := S.L1_ge
  have hM := hM_big S
  have hL1p : 0 < S.L1 := S.L1_pos
  -- κ ≥ 1 / L1
  have hκ1 : 1 ≤ S.X.κ * S.L1 := by
    rw [div_le_iff₀ hκ0] at hκ
    linarith
  have hDd : fineLocalCovConstant (1 / 32) 16 * S.d1 ≤ S.L1 * S.d1 := mul_le_mul_of_nonneg_right hD hd.le
  -- κ tol / 8000 ≥ L2 d1 / (16000 L1)
  have key : S.L2 * S.d1 ≤ 16000 * S.L1 * (S.X.κ * S.tol h / 8000) := by
    have h1 : S.L2 * S.d1 ≤ 2 * S.tol h := by rw [hd2] at htol; linarith
    have h2' : 2 * S.tol h ≤ 2 * S.tol h * (S.X.κ * S.L1) := by
      have := S.tol_pos h
      nlinarith
    nlinarith
  have hbig2 : 1.2e12 * S.L1 ^ 2 * S.d1 ≤ S.L2 * S.d1 := mul_le_mul_of_nonneg_right hM hd.le
  have hfin : (S.L1 + 1) * S.d1 ≤ 16000 * S.L1 * (S.X.κ * S.tol h / 8000) / S.L1 := by
    rw [le_div_iff₀ hL1p]
    nlinarith [mul_pos hL1p hd, mul_pos (mul_pos hL1p hL1p) hd]
  have hfin2 : 16000 * S.L1 * (S.X.κ * S.tol h / 8000) / S.L1 = 16000 * (S.X.κ * S.tol h / 8000) := by
    field_simp
  rw [hfin2] at hfin
  nlinarith

/-- **The small forward KL margin** `1792 (…)² ≤ θ c/𝔏₂ = κ/(8000 𝔏₂)` of the Euler look-ahead point at the last coarse scale. -/
theorem small_kl_margin {h : ℝ} (hlo : S.hF ≤ h) (h2 : h ≤ 2 * S.hF) :
    1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * S.d1) / (1 / 32)) ^ 2 ≤ S.X.κ / (8000 * S.L2) := by
  have hd := S.d1_pos
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hh := h_pos S hlo
  have hhd := h_d1_le_two S h2
  have hhx : h ≤ 1 / S.L2 ^ 5 * 2 := by
    have h1 : h ≤ 2 * (1 / S.L2 ^ 5) := by
      have hh' := S.sched.hF_pos
      have e := S.sched.retainedCal_hF_mul_d1
      have : S.hF ≤ S.hF * S.d1 := by
        have : (1 : ℝ) ≤ S.d1 := hd1_one S
        nlinarith
      rw [e] at this
      linarith
    linarith
  have hL5 : (100000000 : ℝ) ≤ S.L2 ^ 5 := by
    have : (147460 : ℝ) ^ 5 ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hbig 5
    nlinarith [(by norm_num : (100000000 : ℝ) ≤ 147460 ^ 5)]
  have h6 : 6 * h ≤ 1 := by
    have : 1 / S.L2 ^ 5 ≤ 1 / 100000000 := one_div_le_one_div_of_le (by norm_num) hL5
    linarith
  have hexp : Real.exp (3 * h) ^ 2 = Real.exp (6 * h) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hE := exp_sub_one_le_three_mul (by linarith : 0 ≤ 6 * h) h6
  have hE0 : 0 ≤ Real.exp (6 * h) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ 6 * h)]
  rw [hexp]
  set E := Real.exp (6 * h) - 1 with hEdef
  have hEd : E * S.d1 ≤ 18 * (h * S.d1) := by nlinarith
  have hEd2 : E * S.d1 ≤ 36 / S.L2 ^ 5 := by
    have : 18 * (h * S.d1) ≤ 18 * (2 / S.L2 ^ 5) := by nlinarith
    have e : 18 * (2 / S.L2 ^ 5) = 36 / S.L2 ^ 5 := by ring
    linarith
  have e : E * (5 / 2 * 16 * S.d1) / (1 / 32) = 1280 * (E * S.d1) := by ring
  rw [e]
  have h1 : 1280 * (E * S.d1) ≤ 1280 * (36 / S.L2 ^ 5) := by nlinarith
  have h2' : 0 ≤ 1280 * (E * S.d1) := by positivity
  have h3 := pow_le_pow_left₀ h2' h1 2
  have h4 : (1280 * (36 / S.L2 ^ 5)) ^ 2 = 2123366400 / S.L2 ^ 10 := by
    field_simp; ring
  rw [h4] at h3
  have hκ := inv_kappa_le S
  have hκ0 := S.X.κ_pos
  have hL1 := S.L1_ge
  have hL1p : 0 < S.L1 := S.L1_pos
  have hL12 := S.L1_le_L2
  have hκ1 : 1 ≤ S.X.κ * S.L1 := by
    rw [div_le_iff₀ hκ0] at hκ
    linarith
  have hbig9 : (147460 : ℝ) ^ 9 ≤ S.L2 ^ 9 := pow_le_pow_left₀ (by norm_num) hbig 9
  have h5 : 1792 * (2123366400 / S.L2 ^ 10) ≤ S.X.κ / (8000 * S.L2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hL2L1 : S.L2 ^ 10 = S.L2 ^ 9 * S.L2 := by ring
    have hκL2 : 1 ≤ S.X.κ * S.L2 := by nlinarith
    have h8 : (147460 : ℝ) ^ 8 ≤ S.L2 ^ 8 := pow_le_pow_left₀ (by norm_num) hbig 8
    have hc : (1792 * 2123366400 * 8000 : ℝ) ≤ 147460 ^ 8 := by norm_num
    have h9 : S.L2 ^ 10 = S.L2 ^ 8 * (S.L2 * S.L2) := by ring
    have hL2p : 0 < S.L2 := hL2
    have hA : (1792 * 2123366400 * 8000 : ℝ) ≤ S.L2 ^ 8 := hc.trans h8
    have hB : S.L2 ^ 8 * S.L2 ≤ S.L2 ^ 8 * S.L2 * (S.X.κ * S.L2) := by nlinarith [mul_pos (pow_pos hL2p 8) hL2p]
    nlinarith [mul_pos (pow_pos hL2p 8) hL2p]
  linarith

end LastCoarse

end SqrtDiffusion.Algorithm.DirectApprox
