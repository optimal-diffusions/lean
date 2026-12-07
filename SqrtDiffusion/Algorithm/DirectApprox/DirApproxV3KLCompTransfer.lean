import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertShift
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSound
import SqrtDiffusion.Tests.ApproxMoment.KLSoundNodes

/-!
# Completeness (iii), exact-score comparison to the computed points: the point-level transfer

`docs/implementation/T5-v3-comp-transfer.md`.  Manuscript: `prop:predictor-certificate`(iii) and its proof, `lem:shift`, `lem:kl-euler-moments`.

The hypotheses of (iii) are stated for the exact-score comparison (cache `m_s(z)`, Euler points `z + (v - 1) m_s(z)`, exact auxiliary points
`x̄`); the tests are executed at the computed points (`z + (v - 1) m̂^cache`, computed auxiliary points `x`).  Everything below is deterministic and
pointwise.

* `CompShiftNum`: the numerical guards of `lem:shift` (`SpatialShiftConditions` without the posterior facts);
* `compTransfer_target_le`: `|A_{u,x}|_F ≤ 3 max(1, 4B) + (√B + 3 max(1, 4B) δ + E)²` at a computed point `x` within `δ` of an exact point `x̄` with
  `|Ā|_F ≤ B` (about the exact cache), exponential moment `(c, K)` at `x̄`, cache error `E` (via `dirComp_target_le_of_shift`);
* `compTransfer_expMoment_euler`, `compTransfer_expMoment_aux`: the exponential moment at the exact Euler points / at an exact auxiliary point from the
  starting moment (`forwardPosteriorMoments`);
* `compTransfer_hAE_family`: every Euler quadrature point `v_θ` (the hypothesis `hAE`): `klEulerFamily_of_tests` at the exact cache, then the transfer;
* `compTransfer_kl_computed`: the forward KL at the computed Euler point from the exact one (`lem:shift`, `eq:kl-shift`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Tests SqrtDiffusion.Algorithm.Execution

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The numerical guards of `lem:shift`** at the displacement bound `δ`: the conditions of
`Tests.SpatialShiftConditions` that do not mention the posterior (exponential moment `(c, K)`, radius `R`). -/
structure CompShiftNum (c K R δ : ℝ) : Prop where
  hc : 0 < c
  hK : 1 ≤ K
  hR : 0 ≤ R
  hKR : K ≤ R ^ 2
  hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2
  hδR : δ * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)
  hδq : δ ^ 2 / c ≤ 1

/-- **`SpatialShiftConditions` at an exact point** from its exponential moment, a covariance bound and the guards. -/
theorem compTransfer_shiftConditions {u c K R δ Lc : ℝ} {xe xc : EuclideanSpace ℝ ι}
    (hnum : CompShiftNum c K R δ) (hδ : ‖xc - xe‖ ≤ δ)
    (hexp : PosteriorExpMoment prior u xe c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u xe)) ≤ Lc) :
    SpatialShiftConditions prior u c K R (max 1 Lc) xe (xc - xe) :=
  dirCert_spatialShift_of_accepted prior u c K R Lc xe (xc - xe) hnum.hc hnum.hK hnum.hR hnum.hKR
    (le_trans (mul_le_mul_of_nonneg_right hδ hnum.hR) hnum.hδR)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hδ 2) hnum.hc.le) hnum.hδq)
    hnum.hradius hexp hcov

/-- **The second moment at a computed point from the exact-score point** (`lem:shift`, proof of
`prop:predictor-certificate`(iii)): `|A_{u,x}|_F ≤ 3 max(1, 4B) + (√B + 3 max(1, 4B) δ + E)²`. -/
theorem compTransfer_target_le {s v c K R B E δ : ℝ} {z cache xe xc : EuclideanSpace ℝ ι}
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hnum : CompShiftNum c K R δ) (hδ : ‖xc - xe‖ ≤ δ)
    (hexp : PosteriorExpMoment prior (s + Real.log v) xe c K)
    (hA : approxMomTarget prior s v (Channel.posteriorMean prior s z) xe ≤ B) :
    approxMomTarget prior s v cache xc ≤
      3 * max 1 (4 * B) + (Real.sqrt B + 3 * max 1 (4 * B) * δ + E) ^ 2 := by
  have hcov := (approxMom_momentImplied_certificates prior s v hv1 hv2 (Channel.posteriorMean prior s z) xe).2.2
  have hcov' : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) xe)) ≤ 4 * B :=
    hcov.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hsh := compTransfer_shiftConditions prior hnum hδ hexp hcov'
  have hvirt : ‖v⁻¹ • Channel.posteriorMean prior (s + Real.log v) xe - Channel.posteriorMean prior s z‖ ≤
      Real.sqrt B := by
    have := approxMom_offset_le_sqrt_target prior s v (Channel.posteriorMean prior s z) xe B hA
    exact this
  exact dirComp_target_le_of_shift prior s v c K R (max 1 (4 * B)) E δ (Real.sqrt B) z cache xe xc hv1 hcache
    hsh hδ hvirt

/-- **The exponential moment at an exact Euler point** `z + (v - 1) m_s(z)` from the starting moment. -/
theorem compTransfer_expMoment_euler {s κ K0 v : ℝ} {z : EuclideanSpace ℝ ι} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hv1 : 1 ≤ v) (hv2 : v ≤ 1 + min (κ / 2) 1) :
    PosteriorExpMoment prior (s + Real.log v) (cachedEulerPoint z (Channel.posteriorMean prior s z) v)
      (forwardMomentsExp κ) (forwardMomentsConst κ * K0) := by
  have := posteriorExpMoment_cachedEuler prior (z := z) (cache := Channel.posteriorMean prior s z) (d1 := 0) hκ hK0 hm
    (by simp) hv1 hv2
  simpa using this

/-- **The exponential moment at an exact auxiliary point** `x̄` at time `s + 3h`, within `r` of the exact Euler look-ahead point:
`PosteriorExpMoment` with the exponent of `forwardMomentsExp κ` and level `C(K₀ + r²)`. -/
theorem compTransfer_expMoment_aux {s h κ K0 r : ℝ} {z xe : EuclideanSpace ℝ ι} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar κ)
    (hxe : ‖xe - cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))‖ ≤ r) :
    PosteriorExpMoment prior (s + 3 * h) xe (forwardMomentsExp κ)
      (forwardMomentsConst κ * (K0 + r ^ 2)) := by
  have hpt : channelEulerPoint prior s (3 * h) z
      (xe - cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) = xe := by
    unfold channelEulerPoint cachedEulerPoint
    module
  obtain ⟨-, hI, -, -⟩ := forwardPosteriorMoments prior s (3 * h) z
    (xe - cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) hκ hK0 hm (by linarith) h3
  rw [hpt] at hI
  refine ⟨hI.1, hI.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC := (forwardMomentsConst_pos κ).le
  have hr2 : ‖xe - cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hxe 2
  exact mul_le_mul_of_nonneg_left (by linarith) hC


/-- The displacement of a computed Euler point `z + (v - 1) m̂` from the exact one `z + (v - 1) m_s(z)`, for `1 ≤ v ≤ e^{3h}`. -/
theorem compTransfer_euler_displacement {s h v E : ℝ} {z cache : EuclideanSpace ℝ ι} (hh0 : 0 ≤ h)
    (hupper : 3 * h ≤ Real.log 2) (hv1 : 1 ≤ v) (hv : v ≤ Real.exp (3 * h)) (hE : 0 ≤ E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E) :
    ‖cachedEulerPoint z cache v - cachedEulerPoint z (Channel.posteriorMean prior s z) v‖ ≤ 6 * h * E := by
  have hb := exp_three_mul_scale_bounds h hh0 hupper
  have hxc : cachedEulerPoint z cache v - cachedEulerPoint z (Channel.posteriorMean prior s z) v =
      (v - 1) • (cache - Channel.posteriorMean prior s z) := by
    unfold cachedEulerPoint; module
  rw [hxc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_left hcache (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hb.2.2.1]) hE)

/-- **The forward KL at the computed Euler point from the exact one** (`lem:shift`, `eq:kl-shift`, and the proof of
`prop:predictor-certificate`(iii)): with the exact forward KL `≤ ε`, the exact look-ahead second moment `≤ B`, the cache error `E` and the
guards at the displacement `6hE`,
`KL(ν_{s,z}‖ν_{s+3h,Z^E(u₊)}) ≤ ε + 12 h E √B + 108 max(1, 4B) h² E²`. -/
theorem compTransfer_kl_computed {s h κ K0 ε B E c K R : ℝ} {z cache : EuclideanSpace ℝ ι}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hE : 0 ≤ E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hc : c ≤ forwardMomentsExp κ) (hK : forwardMomentsConst κ * K0 ≤ K)
    (hnum : CompShiftNum c K R (6 * h * E))
    (hKLex : approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ ε)
    (hlook : approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ B) :
    approxKLForward prior s h z cache ≤ ε + 12 * h * E * Real.sqrt B + 108 * max 1 (4 * B) * h ^ 2 * E ^ 2 := by
  have hupper : 3 * h ≤ Real.log 2 := h3.trans (forwardMomentsTauStar_le_log_two hκ)
  obtain ⟨hv1, hv2, -, -, -⟩ := exp_three_mul_scale_bounds h hh0 hupper
  have hv2' : Real.exp (3 * h) ≤ 1 + min (κ / 2) 1 := exp_le_of_le_forwardMomentsTauStar hκ h3
  set v := Real.exp (3 * h) with hv
  set m := Channel.posteriorMean prior s z with hmdef
  set xe := cachedEulerPoint z m v with hxe
  set xc := cachedEulerPoint z cache v with hxc
  have hlog : Real.log v = 3 * h := by rw [hv, Real.log_exp]
  have hδ : ‖xc - xe‖ ≤ 6 * h * E :=
    compTransfer_euler_displacement prior hh0 hupper hv1 le_rfl hE hcache
  have hexp := dirCert_expMoment_weaken prior (compTransfer_expMoment_euler prior hκ hK0 hm hv1 hv2') hc hK
  have hcov := (approxMom_momentImplied_certificates prior s v hv1 hv2 m xe).2.2
  have hcov' : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) xe)) ≤ 4 * B :=
    hcov.trans (mul_le_mul_of_nonneg_left hlook (by norm_num))
  have hsh := compTransfer_shiftConditions prior hnum hδ hexp hcov'
  have hctrl := (dirCert_shift_control prior (s + Real.log v) c K R (max 1 (4 * B)) xe xc hsh).2.2.2 s z
  have hmean := dirCert_mean_offset_le prior s v hv1 hv2 z m xe B 0 hlook (by simp [hmdef])
  have hin := (le_abs_self _).trans (abs_real_inner_le_norm (xc - xe)
    (Channel.posteriorMean prior (s + Real.log v) xe - Real.exp (s + Real.log v - s) • m))
  have hexpv : Real.exp (s + Real.log v - s) = v := by
    rw [add_sub_cancel_left, Real.exp_log (by linarith)]
  rw [hexpv] at hin hctrl
  have hprod : ‖xc - xe‖ * ‖Channel.posteriorMean prior (s + Real.log v) xe - v • m‖ ≤
      (6 * h * E) * (2 * (Real.sqrt B + 0)) :=
    mul_le_mul hδ hmean (norm_nonneg _) (by positivity)
  have hsq : ‖xc - xe‖ ^ 2 ≤ (6 * h * E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hsq' := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3 * max 1 (4 * B))
  have hKLeq : approxKLForward prior s h z cache =
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) xc)).toReal := by
    rw [hlog]; rfl
  have hKLeq' : approxKLForward prior s h z m =
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) xe)).toReal := by
    rw [hlog]; rfl
  rw [hKLeq]
  rw [← hKLeq'] at hctrl
  nlinarith only [hctrl, hin, hprod, hsq', hKLex]


/-- The bound `e^ε (L + γ̄ T)` of `lem:kl-euler-moments` (`klEulerFamily_of_tests`) on the exact second moments at the intermediate Euler points,
`γ̄ = (e^{3h} - 1)²/2`, `T = e (4 C K₀/c)² + (8/c)²`, `c = forwardMomentsExp κ`, `C = forwardMomentsConst κ`. -/
def compEulerFamilyBound (κ K0 h L ε : ℝ) : ℝ :=
  Real.exp ε * (L + (Real.exp (3 * h) - 1) ^ 2 / 2 *
    (Real.exp 1 * (4 * (forwardMomentsConst κ * K0) / forwardMomentsExp κ) ^ 2 + (8 / forwardMomentsExp κ) ^ 2))

/-- **The second moments at every Euler quadrature point** (the hypothesis `hAE` of the assembly): from the exact-score comparison (starting
covariance `≤ B_x`, exact look-ahead second moment `≤ B_x`, exact forward KL `≤ ε`, starting exponential moment), every computed Euler point
`z + (v_θ - 1) m̂^cache`, `θ ∈ [0,1]`, has `|A|_F ≤ 3 max(1, 4B') + (√B' + 3 max(1, 4B')·6hE + E)²`, `B' = e^ε(B_x + γ̄ T)`
(`lem:kl-euler-moments` at the exact cache, then `lem:shift`). -/
theorem compTransfer_hAE_family {s h κ K0 Bx ε E c K R : ℝ} {z cache : EuclideanSpace ℝ ι}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hBx : 0 ≤ Bx)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Bx)
    (hlook : approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ Bx)
    (hKL : approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ ε)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    (hs2 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤ forwardMomentsExp κ / 4)
    (hE : 0 ≤ E) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hc : c ≤ forwardMomentsExp κ) (hK : forwardMomentsConst κ * K0 ≤ K)
    (hnum : CompShiftNum c K R (6 * h * E)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    approxMomTarget prior s (klScale (Real.exp (3 * h)) θ) cache
        (cachedEulerPoint z cache (klScale (Real.exp (3 * h)) θ)) ≤
      3 * max 1 (4 * compEulerFamilyBound κ K0 h Bx ε) +
        (Real.sqrt (compEulerFamilyBound κ K0 h Bx ε) +
          3 * max 1 (4 * compEulerFamilyBound κ K0 h Bx ε) * (6 * h * E) + E) ^ 2 := by
  have hupper : 3 * h ≤ Real.log 2 := h3.trans (forwardMomentsTauStar_le_log_two hκ)
  obtain ⟨hvp1, hvp2, -, -, -⟩ := exp_three_mul_scale_bounds h hh0 hupper
  have hv1 := one_le_klScale hvp1 hθ0
  have hvle := klScale_le hvp1 hθ1
  have hv2 : klScale (Real.exp (3 * h)) θ ≤ 2 := hvle.trans hvp2
  have hv2' : klScale (Real.exp (3 * h)) θ ≤ 1 + min (κ / 2) 1 :=
    hvle.trans (exp_le_of_le_forwardMomentsTauStar hκ h3)
  have hfam := klEulerFamily_of_tests prior hκ hK0 hm hh0 h3 hBx hstart hlook hKL hs1 hs2 hθ0 hθ1
  have hA : approxMomTarget prior s (klScale (Real.exp (3 * h)) θ) (Channel.posteriorMean prior s z)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)) ≤
      compEulerFamilyBound κ K0 h Bx ε := hfam.1
  have hexp := dirCert_expMoment_weaken prior (compTransfer_expMoment_euler prior hκ hK0 hm hv1 hv2') hc hK
  exact compTransfer_target_le prior hv1 hv2 hcache hnum
    (compTransfer_euler_displacement prior hh0 hupper hv1 hvle hE hcache) hexp hA

/-- **The second moment at a computed auxiliary point from its exact counterpart** (the hypothesis `hAA`): the exact auxiliary point `x̄` has
second moment `≤ B` about the exact cache, lies within `r` of the exact Euler look-ahead point (exponential moment from the starting moment), and
the computed point `x` is within `δ` of `x̄`. -/
theorem compTransfer_hAA_point {s h κ K0 B E c K R r δ : ℝ} {z cache xe xc : EuclideanSpace ℝ ι}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hc : c ≤ forwardMomentsExp κ) (hK : forwardMomentsConst κ * (K0 + r ^ 2) ≤ K)
    (hnum : CompShiftNum c K R δ) (hδ : ‖xc - xe‖ ≤ δ)
    (hxe : ‖xe - cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))‖ ≤ r)
    (hA : approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z) xe ≤ B) :
    approxMomTarget prior s (Real.exp (3 * h)) cache xc ≤
      3 * max 1 (4 * B) + (Real.sqrt B + 3 * max 1 (4 * B) * δ + E) ^ 2 := by
  have hupper : 3 * h ≤ Real.log 2 := h3.trans (forwardMomentsTauStar_le_log_two hκ)
  obtain ⟨hv1, hv2, -, -, -⟩ := exp_three_mul_scale_bounds h hh0 hupper
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hexp0 := compTransfer_expMoment_aux prior hκ hK0 hm hh0 h3 hxe
  have hexp := dirCert_expMoment_weaken prior hexp0 hc hK
  rw [← hlog] at hexp
  exact compTransfer_target_le prior hv1 hv2 hcache hnum hδ hexp hA

end SqrtDiffusion.Algorithm.DirectApprox
