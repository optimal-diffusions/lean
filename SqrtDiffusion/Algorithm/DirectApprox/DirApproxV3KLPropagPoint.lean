import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomShift
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertTransfer

/-!
# Propagation (`lem:propagation` (c)), point level: accepted computed tests give the exact-score certificates of `RhoGood`

`docs/implementation/T5-v3-propagation.md`.  Deterministic transfer from a *computed* tested point `x` (accepted second moment test
`|A_{u,x}|_F ≤ B`, cache error `E_c`) to its exact-score counterpart `y` (displacement `‖y - x‖ ≤ r`) through `lem:shift`
(`dirDom_exact_point_certs`, `dirCert_shift_control`).  The constants produced by the transfer are *larger* than the constants of the
record `RhoGood` (`12 L`, `3 L`, `2/b`, `3 L`): the transferred covariance bound is `3 max(1, L_acc)` with `L_acc = 44 κ L_h` (soundness),
the transferred second moment is `3 max(1, L_acc) + M'^2`, `M' = 2(√B + E_c) + 3 max(1, L_acc) r`, `B = 11 κ L_h`.  They meet the constants
of `RhoGood` exactly when the scalar margins `hM`, `hKLm` below hold, which requires the critical factor `κ` of the second moment test to be
small (`176 κ < 3`, e.g. `κ ≤ 1/64`) and `κ_mix ≤ 1`; see `dirSide_margins_scalar` (`DirApproxSideKappa`).

* `dirKL_prop_euler_fields`: `cov_euler`, `mean_euler`, `kl_euler` of `RhoGood` at the exact Euler look-ahead point;
* `dirKL_prop_aux_cert`: `AuxMomentCert` at the exact auxiliary point.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory InformationTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.RhoJ SqrtDiffusion.Algorithm.Execution

section Point

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The fields `cov_euler`, `mean_euler`, `kl_euler` of `RhoGood` at the exact Euler look-ahead point** from the accepted second moment test
at the computed Euler point `x_E = z + (e^{3h} - 1) ĉ`, the forward KL certificate at `x_E` and the cache error.  The shift of `lem:shift` is by
`(e^{3h} - 1)(m_s(z) - ĉ)`, of norm `≤ 6 h E_c`. -/
theorem dirKL_prop_euler_fields (s h c R Lacc Ec B k0 L b : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (hEc : 0 ≤ Ec)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hΔ : 6 * h * Ec * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hΔq : (6 * h * Ec) ^ 2 / c ≤ 1)
    (hexp : PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))) ≤ Lacc)
    (hA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ B)
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ k0)
    (hcovm : 3 * max 1 Lacc ≤ 12 * L)
    (hMe : (2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * (6 * h * Ec)) ^ 2 ≤ 3 * L)
    (hKLm : k0 + 6 * h * Ec * (2 * (Real.sqrt B + Ec)) + 3 * max 1 Lacc * (6 * h * Ec) ^ 2 ≤ 2 / b) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)))
        ≤ 12 * L ∧
      ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤ 3 * L ∧
      klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2 / b) := by
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh h3
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hyx : coarseTrajectoryEuler prior s h z - Tests.cachedEulerPoint z cache (Real.exp (3 * h)) =
      (Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache) := by
    rw [← dirDom_euler_shift_eq prior s h z cache]; abel
  have hn := norm_dirDom_euler_shift_le prior s h Ec z cache hh h3 hEc hcache
  have hexp' := hexp
  have hcov' := hcov
  rw [← hlog] at hexp' hcov'
  have hsh := dirCert_spatialShift_of_accepted prior (s + Real.log (Real.exp (3 * h))) c K R Lacc
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
    (coarseTrajectoryEuler prior s h z - Tests.cachedEulerPoint z cache (Real.exp (3 * h))) hc hK hR hKR
    (by rw [hyx]; exact le_trans (mul_le_mul_of_nonneg_right hn hR) hΔ)
    (by rw [hyx]; exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) hc.le) hΔq)
    hradius hexp' hcov'
  have hctrl := dirCert_shift_control prior (s + Real.log (Real.exp (3 * h))) c K R (max 1 Lacc)
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) (coarseTrajectoryEuler prior s h z) hsh
  have key := dirDom_euler_point_certs prior s h c K R Lacc Ec B z cache hh h3 hEc hc hK hR hKR hΔ hΔq hradius
    hexp hcov hA hcache
  refine ⟨key.2.1.trans hcovm, key.2.2.trans hMe, ?_⟩
  -- the forward KL at the exact Euler point
  have hfin := klDiv_posterior_pair_ne_top prior s (s + 3 * h) z (coarseTrajectoryEuler prior s h z)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hctrl.2.2.2 s z
  rw [hlog] at h1
  rw [hyx] at h1
  have hmoff := dirCert_mean_offset_le prior s (Real.exp (3 * h)) hv hvhi z cache
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) B Ec hA hcache
  rw [hlog] at hmoff
  have hLg : 0 ≤ max 1 Lacc := le_trans zero_le_one (le_max_left _ _)
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm
    ((Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache))
    (Channel.posteriorMean prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) -
      Real.exp (s + 3 * h - s) • Channel.posteriorMean prior s z))
  have e3 : Real.exp (s + 3 * h - s) = Real.exp (3 * h) := by ring_nf
  rw [e3] at hinner h1
  have hprod := mul_le_mul hn hmoff (norm_nonneg _) (by positivity)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (show 0 ≤ 3 * max 1 Lacc by positivity)
  nlinarith only [h1, hKL, hinner, hprod, hq, hKLm]

/-- **`AuxMomentCert` at the exact auxiliary point `y`** from the accepted second moment test at the computed point `x`, the displacement
`‖y - x‖ ≤ r` and the margin `hM`. -/
theorem dirKL_prop_aux_cert (s h c K R Lacc Ec B r L : ℝ) (z cache x y : EuclideanSpace ℝ ι)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hrR : r * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)) (hrq : r ^ 2 / c ≤ 1)
    (hr : ‖y - x‖ ≤ r) (hr0 : 0 ≤ r)
    (hexp : PosteriorExpMoment prior (s + 3 * h) x c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) x)) ≤ Lacc)
    (hA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache x ≤ B)
    (hM : 3 * max 1 Lacc + (2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r) ^ 2 ≤ 3 * L) :
    AuxMomentCert prior s (Real.exp (3 * h)) L z y := by
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh h3
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hexp' := hexp
  have hcov' := hcov
  rw [← hlog] at hexp' hcov'
  have key := dirDom_exact_point_certs prior s (Real.exp (3 * h)) c K R Lacc Ec B r z cache x y hv hvhi hc hK hR hKR
    (le_trans (mul_le_mul_of_nonneg_right hr hR) hrR)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) hc.le) hrq)
    hradius hexp' hcov' hA hcache hr hr0
  obtain ⟨-, -, -, k4⟩ := key
  have hLg : 0 ≤ 3 * max 1 Lacc := by positivity
  have hsq := sq_nonneg (2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r)
  exact ⟨k4.1.trans hM, k4.2.1.trans (by linarith), k4.2.2.trans (by linarith)⟩

end Point

end SqrtDiffusion.Algorithm.DirectApprox
