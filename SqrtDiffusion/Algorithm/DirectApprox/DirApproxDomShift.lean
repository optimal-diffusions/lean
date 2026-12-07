import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertShift
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropStage
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode
import SqrtDiffusion.Tests.MixedTimeShiftCompleteness

/-!
# Transfer of certificates from computed tested points to the exact-score tested points (gap C)

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, "Transfer of posterior
certificates" (`lem:shift`(a),(b), displacement `x̄ − x`), so that `prop:approximate-exact-counterpart` applies
to the exact-score construction.  Everything in this file is deterministic.

* **Exponent bookkeeping** (`dirDom_exp_after_shift`).  `lem:shift`(a) maps the exponential moment bound
  `(c, K)` at a computed point to `(c/6, (17+c)K)` at the exact point.  The exponent `1/32` that `RhoGood` asks
  for at the exact points therefore needs `c ≥ 3/16` at the computed points, with level `K` such that
  `(17 + c) K ≤ 16 d1`.  The *side family at exponent `3/16`* (`dirDomMomSetOf`, `dirDomSide`) is the side family
  `dirPropSide` of the executed tests with `(3/16, K)` in place of `(1/32, K)`; it is contained in `dirPropSide`
  (`PosteriorExpMoment.mono`, `.mono_budget`) so every existing guarantee that consumes `dirPropSide` applies
  on it, and it additionally supplies the moment at the exact points after the shift.
* **Point-level transfer** (`dirDom_exact_point_certs`): from the accepted second moment test at a computed
  point `x` (`|A_{u,x}|_F ≤ B`), the cache accuracy, the exponential moment bound and the covariance bound at `x`,
  and a displacement `‖y − x‖ ≤ r` to the exact counterpart `y`, the exact point `y` satisfies the exponential
  moment `(c/6, (17+c)K)`, the covariance bound `3 max(1, L_acc)`, the mean offset bound, and the
  second moment certificate `AuxMomentCertG` (the certificate used by `RhoGood`).
* **Euler look-ahead point** (`dirDom_euler_point_certs`, `dirDom_jeffreys_exact_euler`): the exact Euler point
  `z + (e^{3h} − 1) m_s(z)` is the computed Euler point shifted by `(v−1)(m_s(z) − m̂)`; the symmetric
  Jeffreys divergence of `RhoGood.jeffreys` transfers under the variance premise of
  `Tests.abs_jeffreys_posterior_shift_sub_le_source` (the manuscript transfers only the forward KL; see
  `docs/implementation/T5-domination.md`, section 2).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory InformationTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.RhoJ SqrtDiffusion.Algorithm.Execution

universe u

/-! ### Exponent bookkeeping -/

section Exponent

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exponent that the computed points must carry so that the shift returns `1/32`. -/
def domExponent : ℝ := 3 / 16

/-- The level of the computed side family: `(17 + 3/16)·(8 d1/9) = 275 d1/18 ≤ 16 d1`. -/
def domLevel (d1 : ℝ) : ℝ := 8 * d1 / 9

theorem domExponent_div_six : domExponent / 6 = 1 / 32 := by
  unfold domExponent; norm_num

theorem domLevel_shift_le {d1 : ℝ} (hd1 : 0 ≤ d1) : (17 + domExponent) * domLevel d1 ≤ 16 * d1 := by
  unfold domExponent domLevel; nlinarith

/-- The side family at exponent `3/16` implies the family at `(1/32, 16 d1)` at the same point. -/
theorem dirDom_exp_side_to_base {u : ℝ} {x : EuclideanSpace ℝ ι} {d1 : ℝ} (hd1 : 0 ≤ d1)
    (h : PosteriorExpMoment prior u x domExponent (domLevel d1)) :
    PosteriorExpMoment prior u x (1 / 32) (16 * d1) :=
  (h.mono (by unfold domExponent; norm_num)).mono_budget
    (by unfold domLevel; nlinarith)

/-- **Exponent bookkeeping after the shift**: the exponential moment bound `(3/16, 8 d1/9)` at the computed
point `x` and the shift hypotheses at displacement `y − x` give `(1/32, 16 d1)` at the exact point `y`. -/
theorem dirDom_exp_after_shift {u R Lg d1 : ℝ} {x y : EuclideanSpace ℝ ι} (hd1 : 0 ≤ d1)
    (h : Tests.SpatialShiftConditions prior u domExponent (domLevel d1) R Lg x (y - x)) :
    PosteriorExpMoment prior u y (1 / 32) (16 * d1) := by
  have h1 := (dirCert_shift_control prior u domExponent (domLevel d1) R Lg x y h).1
  rw [domExponent_div_six] at h1
  exact h1.mono_budget (domLevel_shift_le hd1)

/-- General form: any `c` with `1/32 ≤ c/6` and any level `K` with `(17+c) K ≤ D`. -/
theorem dirDom_exp_after_shift_general {u c K R Lg D : ℝ} {x y : EuclideanSpace ℝ ι}
    (hc6 : 1 / 32 ≤ c / 6) (hDK : (17 + c) * K ≤ D)
    (h : Tests.SpatialShiftConditions prior u c K R Lg x (y - x)) :
    PosteriorExpMoment prior u y (1 / 32) D :=
  (((dirCert_shift_control prior u c K R Lg x y h).1).mono hc6).mono_budget hDK

end Exponent

/-! ### The side family at exponent `3/16` -/

section Side

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirPropConsts)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- `dirPropMomSetOf` with the exponential moment at `(3/16, K')` in place of `(1/32, k.K)`. -/
def dirDomMomSetOf (K' : ℝ) (u : ℝ) (x : Ω → EuclideanSpace ℝ ι)
    (g : Ω → DirApproxCovSeed ι P.Jcov) : Set Ω :=
  {q | PosteriorExpMoment prior u (x q) domExponent K' ∧
    DirPropMomScore prior P k (Oracle.normalizedField score) u (x q) (g q)}

theorem dirDomMomSetOf_subset {K' : ℝ} (hK : K' ≤ k.K) (u : ℝ) (x : Ω → EuclideanSpace ℝ ι)
    (g : Ω → DirApproxCovSeed ι P.Jcov) :
    dirDomMomSetOf prior P score k K' u x g ⊆ dirPropMomSetOf prior P score k u x g := by
  intro q hq
  exact ⟨(hq.1.mono (by unfold domExponent; norm_num)).mono_budget hK, hq.2⟩

/-- **The side family with the exponential moments at exponent `3/16` and level `K'`.** -/
def dirDomSide (K' : ℝ) (mixedSide : Set Ω) : DirApproxSlot P → Set Ω
  | .startCov => dirDomMomSetOf prior P score k K' s (fun q => q.1) (fun q => q.2 .startCov)
  | .eulerCov => dirDomMomSetOf prior P score k K' (s + 3 * h)
      (fun q => dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) (fun q => q.2 .eulerCov)
  | .mixed => mixedSide
  | .node _ _ _ => univ
  | .auxCov kk p => dirDomMomSetOf prior P score k K' (s + 3 * h)
      (fun q => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) kk p)
      (fun q => q.2 (.auxCov kk p))
  | .validation _ _ => univ

/-- Every history of the `3/16` side family satisfies the side conditions `dirPropSide` of the executed
tests (the form consumed by `dirProp_*`, `dirWire_*`), so the existing guarantees apply on it. -/
theorem dirDomSide_subset {K' : ℝ} (hK : K' ≤ k.K) (mixedSide : Set Ω) (σ : DirApproxSlot P) :
    dirDomSide prior P hJ s h score k K' mixedSide σ ⊆
      dirPropSide prior P hJ s h score k mixedSide σ := by
  cases σ with
  | startCov => exact dirDomMomSetOf_subset prior P score k hK _ _ _
  | eulerCov => exact dirDomMomSetOf_subset prior P score k hK _ _ _
  | mixed => exact fun q hq => hq
  | node _ _ _ => exact fun q hq => hq
  | auxCov kk p => exact dirDomMomSetOf_subset prior P score k hK _ _ _
  | validation _ _ => exact fun q hq => hq

end Side


/-! ### The flags of the union bound are monotone in the side family -/

section Flag

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- A smaller side family has a smaller false acceptance event, so the union bounds `dirCert_union_flag_le` and
`dirWire_union_flag_le_mixed` (stated for `dirPropSide`) hold verbatim for the `3/16` side family
`dirDomSide` (`dirDomSide_subset`). -/
theorem dirDom_certFlag_mono (Ec j0 : ℝ) {side side' : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι)}
    (hss : ∀ σ, side σ ⊆ side' σ) (σ : DirApproxSlot P) :
    dirCertFlag prior P hJ s h score Ec j0 side σ ⊆ dirCertFlag prior P hJ s h score Ec j0 side' σ :=
  fun _ hq => ⟨⟨hq.1.1, hss σ hq.1.2⟩, hq.2⟩

theorem dirDom_wireFlag_mono (kn : DirWireNodeConsts) (Ec j0 : ℝ)
    {side side' : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι)}
    (hss : ∀ σ, side σ ⊆ side' σ) (σ : DirApproxSlot P) :
    dirWireFlag prior P hJ s h score kn Ec j0 side σ ⊆ dirWireFlag prior P hJ s h score kn Ec j0 side' σ :=
  fun _ hq => ⟨⟨hq.1.1, hss σ hq.1.2⟩, hq.2⟩

end Flag

/-! ### Point-level transfer -/

section Point

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Certificates at the exact counterpart `y` of a computed tested point `x`.**  Time `u = s + log v`,
`1 ≤ v ≤ 2`.  Hypotheses: the exponential moment bound `(c, K)` and the covariance bound `L_acc` at `x`;
the accepted second moment test `|A_{u,x}|_F ≤ B` for the cache `cache`, whose error is at most `E_c`; the
shift guards of `lem:shift` at the displacement `y − x`, of norm at most `r`. -/
theorem dirDom_exact_point_certs (s v c K R Lacc Ec B r : ℝ) (z cache x y : EuclideanSpace ℝ ι)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 2)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hΔ : ‖y - x‖ * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)) (hΔquad : ‖y - x‖ ^ 2 / c ≤ 1)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hexp : PosteriorExpMoment prior (s + Real.log v) x c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) x)) ≤ Lacc)
    (hA : Tests.approxMomTarget prior s v cache x ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hr : ‖y - x‖ ≤ r) (hr0 : 0 ≤ r) :
    PosteriorExpMoment prior (s + Real.log v) y (c / 6) ((17 + c) * K) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + Real.log v) y)) ≤ 3 * max 1 Lacc ∧
    ‖Channel.posteriorMean prior (s + Real.log v) y - v • Channel.posteriorMean prior s z‖ ≤
      2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r ∧
    RhoJ.AuxMomentCertG prior s v
      (3 * max 1 Lacc + (2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r) ^ 2)
      (3 * max 1 Lacc) ((2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r) ^ 2) z y := by
  have hv : 0 < v := by linarith
  have hsh := dirCert_spatialShift_of_accepted prior (s + Real.log v) c K R Lacc x (y - x) hc hK hR hKR
    hΔ hΔquad hradius hexp hcov
  have hctrl := dirCert_shift_control prior (s + Real.log v) c K R (max 1 Lacc) x y hsh
  obtain ⟨hexp', hcov', hmean', -⟩ := hctrl
  have hLg : 0 ≤ 3 * max 1 Lacc := by positivity
  have hoff := dirCert_mean_offset_le prior s v hvlo hvhi z cache x B Ec hA hcache
  have hmeanY : ‖Channel.posteriorMean prior (s + Real.log v) y - v • Channel.posteriorMean prior s z‖ ≤
      2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r := by
    have e : Channel.posteriorMean prior (s + Real.log v) y - v • Channel.posteriorMean prior s z =
        (Channel.posteriorMean prior (s + Real.log v) y - Channel.posteriorMean prior (s + Real.log v) x) +
        (Channel.posteriorMean prior (s + Real.log v) x - v • Channel.posteriorMean prior s z) := by abel
    rw [e]
    have h1 : ‖Channel.posteriorMean prior (s + Real.log v) y -
        Channel.posteriorMean prior (s + Real.log v) x‖ ≤ 3 * max 1 Lacc * r :=
      hmean'.trans (mul_le_mul_of_nonneg_left hr hLg)
    linarith [norm_add_le (Channel.posteriorMean prior (s + Real.log v) y -
        Channel.posteriorMean prior (s + Real.log v) x)
        (Channel.posteriorMean prior (s + Real.log v) x - v • Channel.posteriorMean prior s z)]
  refine ⟨hexp', hcov', hmeanY, ?_⟩
  set M' := 2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * r with hM'
  have hM0 : 0 ≤ M' := (norm_nonneg _).trans hmeanY
  -- the tested mean offset
  have hoffY : ‖Tests.testedMeanOffset prior s v z y‖ ≤ M' := by
    have e : Tests.testedMeanOffset prior s v z y =
        v⁻¹ • (Channel.posteriorMean prior (s + Real.log v) y - v • Channel.posteriorMean prior s z) := by
      unfold Tests.testedMeanOffset Tests.testedBaseMean
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hv.le]
    calc v⁻¹ * ‖_‖ ≤ 1 * M' := mul_le_mul (inv_le_one_of_one_le₀ hvlo) hmeanY (norm_nonneg _) (by norm_num)
      _ = M' := one_mul _
  have hoff2 : ‖Tests.testedMeanOffset prior s v z y‖ ^ 2 ≤ M' ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hoffY 2
  have hbase : Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s v y)) ≤ 3 * max 1 Lacc := by
    rw [Tests.frobenius_testedBaseCovariance]
    have hv2 : (v⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hv.le) (inv_le_one_of_one_le₀ hvlo)
    calc (v⁻¹) ^ 2 * _ ≤ 1 * (3 * max 1 Lacc) :=
          mul_le_mul hv2 hcov' (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hcert := Tests.testedSecondMomentMatrix_certificates prior s v z y
  refine ⟨?_, hbase, hoff2⟩
  exact hcert.2.2.trans (add_le_add hbase hoff2)

/-- The computed Euler point shifted to the exact one is the exact Euler point of `RhoGood`:
`z + (v−1) ĉ + (v−1)(m_s(z) − ĉ) = z + (v−1) m_s(z)`. -/
theorem dirDom_euler_shift_eq (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s h : ℝ) (z cache : EuclideanSpace ℝ ι) :
    Tests.cachedEulerPoint z cache (Real.exp (3 * h)) +
        (Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache) =
      coarseTrajectoryEuler prior s h z := by
  simp only [Tests.cachedEulerPoint, coarseTrajectoryEuler]
  module

theorem norm_dirDom_euler_shift_le (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s h Ec : ℝ) (z cache : EuclideanSpace ℝ ι) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hEc : 0 ≤ Ec) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    ‖(Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache)‖ ≤ 6 * h * Ec := by
  have := Tests.computedEuler_shift_norm_le prior s h Ec z cache hh h3 hEc hcache
  have e : Channel.posteriorMean prior s z - cache = -(cache - Channel.posteriorMean prior s z) :=
    (neg_sub _ _).symm
  rwa [e, smul_neg, norm_neg]

/-- **Certificates at the exact Euler look-ahead point** (`mean_euler`, `cov_euler`, `exp_euler` of
`RhoGood`) from the accepted second moment test at the computed Euler point `x_E = z + (v−1)ĉ`,
`v = e^{3h}`. -/
theorem dirDom_euler_point_certs (s h c K R Lacc Ec B : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (hEc : 0 ≤ Ec)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hΔ : 6 * h * Ec * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hΔquad : (6 * h * Ec) ^ 2 / c ≤ 1)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hexp : PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))) ≤ Lacc)
    (hA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (c / 6) ((17 + c) * K) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)))
      ≤ 3 * max 1 Lacc ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2 ≤
      (2 * (Real.sqrt B + Ec) + 3 * max 1 Lacc * (6 * h * Ec)) ^ 2 := by
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh h3
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hyx : coarseTrajectoryEuler prior s h z - Tests.cachedEulerPoint z cache (Real.exp (3 * h)) =
      (Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache) := by
    rw [← dirDom_euler_shift_eq prior s h z cache]; abel
  have hn := norm_dirDom_euler_shift_le prior s h Ec z cache hh h3 hEc hcache
  rw [← hlog] at hexp hcov ⊢
  have key := dirDom_exact_point_certs prior s (Real.exp (3 * h)) c K R Lacc Ec B (6 * h * Ec) z cache
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) (coarseTrajectoryEuler prior s h z) hv hvhi hc hK hR hKR
    (by rw [hyx]; exact le_trans (mul_le_mul_of_nonneg_right hn hR) hΔ)
    (by rw [hyx]; refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      hc.le) hΔquad)
    hradius hexp hcov hA hcache (by rw [hyx]; exact hn) (by positivity)
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨k1, k2, ?_⟩
  exact k4.2.2


/-- **Transfer of the symmetric Jeffreys divergence to the exact Euler point** (`RhoGood.jeffreys`).
The mixed-time test certifies the computed Euler point `x_E`; the exact one is `x_E + (v−1)(m_s(z) − ĉ)`.
`Tests.abs_jeffreys_posterior_shift_sub_le_source` bounds the change of the Jeffreys divergence under the
shift, under the variance premise `Var_{ν_{u₊,x_E}}(log dν_{u₊,x_E}/dν_{s,z}) ≤ 1` (the premise
`eq:completeness-hypotheses` of the manuscript).  The conclusion is
`J(ν_{s,z}, ν_{u₊,x̄_E}) ≤ ε + 108 L (h E_c)² + 54 h E_c √L`. -/
theorem dirDom_jeffreys_exact_euler (s h c K R L eps E : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (hE : 0 ≤ E)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (heps : 0 ≤ eps) (hepshi : eps ≤ 1 / 2)
    (H : Tests.MixedTimeShiftConditions prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      ((Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache)) c K R L)
    (hcov0 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L)
    (hJ : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))) ≤
        ENNReal.ofReal eps)
    (hvar : ProbabilityTheory.variance
      (llr (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))
        (Channel.posterior prior s z))
      (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))) ≤ 1) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
      ENNReal.ofReal (eps + 108 * L * (h * E) ^ 2 + 54 * h * E * Real.sqrt L) := by
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh h3
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have H' : Tests.MixedTimeShiftConditions prior (s + Real.log (Real.exp (3 * h)))
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      ((Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache)) c K R L := by
    rw [hlog]; exact H
  have hJ' := hJ
  have hvar' := hvar
  rw [← hlog] at hJ' hvar'
  have hshift := Tests.abs_jeffreys_posterior_shift_sub_le_source prior s (Real.exp (3 * h)) c K R L eps z
    (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
    ((Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - cache)) hv hvhi heps hepshi H' hcov0 hJ' hvar'
  rw [dirDom_euler_shift_eq prior s h z cache, hlog] at hshift
  have hfinite : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≠ ∞ :=
    (jeffreysDiv_ne_top_iff _ _).mpr ⟨klDiv_posterior_pair_ne_top prior _ _ _ _,
      klDiv_posterior_pair_ne_top prior _ _ _ _⟩
  have hn := norm_dirDom_euler_shift_le prior s h E z cache hh h3 hE hcache
  have href := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
  rw [ENNReal.toReal_ofReal heps] at href
  have hL : 0 ≤ L := by linarith [H.L_one]
  have hquad := mul_self_le_mul_self (norm_nonneg _) hn
  have hmquad := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 3 * L by positivity)
  have hmlin := mul_le_mul_of_nonneg_right hn (show 0 ≤ 9 * Real.sqrt L by positivity)
  have hdiff := (le_abs_self _).trans hshift
  rw [← ENNReal.ofReal_toReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [href, hdiff, hmquad, hmlin]

end Point

end SqrtDiffusion.Algorithm.DirectApprox
