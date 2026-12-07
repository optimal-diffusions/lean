import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSlots
import SqrtDiffusion.Tests.NonMixedShiftGeometry

/-! # Completeness (iii): from the exact-score Euler look-ahead point to the computed one

The manuscript's completeness hypotheses (`prop:predictor-certificate`(iii)) are stated at the Euler look-ahead
point `z̄₁ = z + (v₁ - 1) m_s(z)` of the exact-score construction.  The tests are executed at the computed point
`Z^E(u₊) = z + (v₁ - 1) m̂_s^cache`, displaced by `Δ = (v₁ - 1)(m̂^cache - m_s(z))`, whose size is controlled by the
cache error `E` (`‖Δ‖ ≤ 6 h E`).

* `dirComp_euler_target_le`: `|A_{u₊,Z^E(u₊)}|_F ≤ 3 L_g + (B_virt + 18 L_g h E + E)²`, from the posterior shift
  package (`SpatialShiftConditions` at the exact Euler point), the exact mean displacement `B_virt` and the cache
  error `E`.  The right side is `≤ κ L/20` for the margins of the parameter appendix.
* `dirComp_mixed_jeffreys_le`: the mixed-time Jeffreys divergence at the computed Euler point is at most
  `2 θ c/𝔏₂` (`Tests.jeffreys_computedEuler_completeness`, the variance hypothesis of `eq:completeness-hypotheses`),
  in the form needed by `dirComp_decision_mixed`.
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Tests
universe u

section Euler
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The tested quantity at the computed Euler point** from the exact-score data. -/
theorem dirComp_euler_target_le (s h c K R Lg E Bvirt : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (hE : 0 ≤ E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hshift : SpatialShiftConditions prior (s + Real.log (Real.exp (3 * h))) c K R Lg
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))
      ((Real.exp (3 * h) - 1) • (cache - Channel.posteriorMean prior s z)))
    (hvirtual : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + Real.log (Real.exp (3 * h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) -
        Channel.posteriorMean prior s z‖ ≤ Bvirt) :
    approxMomTarget prior s (Real.exp (3 * h)) cache (cachedEulerPoint z cache (Real.exp (3 * h))) ≤
      3 * Lg + (Bvirt + 18 * Lg * h * E + E) ^ 2 := by
  have hv := (exp_three_mul_scale_bounds h hh hupper).1
  have hcert := (approxMomMatrix_certificates prior s (Real.exp (3 * h)) cache
    (cachedEulerPoint z cache (Real.exp (3 * h)))).2.2
  have hcov := frobenius_testedBaseCovariance_le prior s (Real.exp (3 * h)) hv
    (cachedEulerPoint z cache (Real.exp (3 * h)))
  have hctrl := spatialShift_actual_control prior _ _ K R Lg _ _ hshift
  rw [← computedEulerPoint_eq_shift] at hctrl
  have hcov3 := hctrl.2.2.1
  have hmean := meanDisplacementTarget_exp_shift_le prior s h c K R Lg E Bvirt z cache hh hupper hE hcache
    hshift hvirtual
  have hoff : ‖approxMomOffset prior s (Real.exp (3 * h)) cache
      (cachedEulerPoint z cache (Real.exp (3 * h)))‖ ≤ Bvirt + 18 * Lg * h * E + E := by
    have : approxMomOffset prior s (Real.exp (3 * h)) cache
        (cachedEulerPoint z cache (Real.exp (3 * h))) =
        (Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + Real.log (Real.exp (3 * h)))
          (cachedEulerPoint z cache (Real.exp (3 * h))) - cache := rfl
    rw [this]
    exact hmean
  have hoff2 : ‖approxMomOffset prior s (Real.exp (3 * h)) cache
      (cachedEulerPoint z cache (Real.exp (3 * h)))‖ ^ 2 ≤ (Bvirt + 18 * Lg * h * E + E) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hoff 2
  linarith

/-- **The tested quantity at a displaced computed point** (auxiliary points, and the Euler point as the special
case `x_c - x_e = (v - 1)(m̂^cache - m_s(z))`): if the exact-score point `x_e` satisfies the shift package with
the exact mean offset `‖v⁻¹ m(x_e) - m_s(z)‖ ≤ B_virt`, the computed point `x_c` is displaced by at most `δ` and
the cache error is `E`, then `|A_{u,x_c}|_F ≤ 3 L_g + (B_virt + 3 L_g δ + E)²`. -/
theorem dirComp_target_le_of_shift (s v c K R Lg E δ Bvirt : ℝ) (z cache xe xc : EuclideanSpace ℝ ι)
    (hv : 1 ≤ v) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hshift : SpatialShiftConditions prior (s + Real.log v) c K R Lg xe (xc - xe))
    (hδ : ‖xc - xe‖ ≤ δ)
    (hvirtual : ‖v⁻¹ • Channel.posteriorMean prior (s + Real.log v) xe -
      Channel.posteriorMean prior s z‖ ≤ Bvirt) :
    approxMomTarget prior s v cache xc ≤ 3 * Lg + (Bvirt + 3 * Lg * δ + E) ^ 2 := by
  have hvpos : 0 < v := by linarith
  have hinv : 0 ≤ v⁻¹ := inv_nonneg.mpr hvpos.le
  have hinv1 : v⁻¹ ≤ 1 := (inv_le_one₀ hvpos).mpr hv
  have hcert := (approxMomMatrix_certificates prior s v cache xc).2.2
  have hcov := frobenius_testedBaseCovariance_le prior s v hv xc
  have hctrl := spatialShift_actual_control prior _ c K R Lg xe (xc - xe) hshift
  have hxc : xe + (xc - xe) = xc := by abel
  rw [hxc] at hctrl
  have hcov3 := hctrl.2.2.1
  have hmean := hctrl.2.2.2
  have hL0 : 0 ≤ Lg := by linarith [hshift.hL]
  set mxe := Channel.posteriorMean prior (s + Real.log v) xe
  set mxc := Channel.posteriorMean prior (s + Real.log v) xc
  set m0 := Channel.posteriorMean prior s z
  have heq : v⁻¹ • mxc - cache = (v⁻¹ • mxe - m0) + v⁻¹ • (mxc - mxe) + (m0 - cache) := by module
  have hoff : ‖approxMomOffset prior s v cache xc‖ ≤ Bvirt + 3 * Lg * δ + E := by
    have : approxMomOffset prior s v cache xc = v⁻¹ • mxc - cache := rfl
    rw [this, heq]
    have hscale : ‖v⁻¹ • (mxc - mxe)‖ ≤ ‖mxc - mxe‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
      exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans_eq (one_mul _)
    have hcache' : ‖m0 - cache‖ ≤ E := by rw [norm_sub_rev]; exact hcache
    have h3 : ‖mxc - mxe‖ ≤ 3 * Lg * δ :=
      hmean.trans (mul_le_mul_of_nonneg_left hδ (by linarith))
    calc _ ≤ ‖v⁻¹ • mxe - m0 + v⁻¹ • (mxc - mxe)‖ + ‖m0 - cache‖ := norm_add_le _ _
      _ ≤ (‖v⁻¹ • mxe - m0‖ + ‖v⁻¹ • (mxc - mxe)‖) + ‖m0 - cache‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hoff2 : ‖approxMomOffset prior s v cache xc‖ ^ 2 ≤ (Bvirt + 3 * Lg * δ + E) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hoff 2
  linarith

end Euler

section Mixed
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The mixed-time Jeffreys divergence at the computed Euler point** is at most `2 θ c/𝔏₂`, in the form of
`dirComp_decision_mixed`. -/
theorem dirComp_mixed_jeffreys_le {P : DirApproxParams} (s h c K R L E theta cTest L2 : ℝ)
    (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)
    (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2) (hE : 0 ≤ E)
    (hcache : ‖dirApproxVCache P s score z sd - Channel.posteriorMean prior s z‖ ≤ E)
    (htheta : 0 ≤ theta) (hcTest : 0 ≤ cTest) (hL2 : 0 < L2) (hsmall : theta * cTest / L2 ≤ 1 / 2)
    (H : MixedTimeShiftConditions prior (s + Real.log (Real.exp (3 * h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))
      ((Real.exp (3 * h) - 1) • (dirApproxVCache P s score z sd - Channel.posteriorMean prior s z)) c K R L)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))) ≤
          ENNReal.ofReal (theta * cTest / L2))
    (hvar : variance (llr (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))) (Channel.posterior prior s z))
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h)))) ≤ 1)
    (hmargin : 108 * L * (h * E) ^ 2 + 54 * h * E * Real.sqrt L ≤ theta * cTest / L2) :
    (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (dirApproxVEulerPoint P s h score z sd))).toReal ≤ 2 * theta * cTest / L2 := by
  have hb := jeffreys_computedEuler_completeness prior s h c K R L E theta cTest L2 z
    (dirApproxVCache P s score z sd) hh hupper hE hcache htheta hcTest hL2 hsmall H hcov0 hJ hvar hmargin
  have hpos : 0 ≤ 2 * theta * cTest / L2 := by positivity
  rw [Real.log_exp] at hb
  exact ENNReal.toReal_le_of_le_ofReal hpos hb

end Mixed
end SqrtDiffusion.Algorithm.DirectApprox
