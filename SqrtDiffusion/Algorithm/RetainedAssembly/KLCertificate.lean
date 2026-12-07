import SqrtDiffusion.Algorithm.RetainedComparison.InductionChain

/-!
# The retained exact-score comparison with a KL certificate at the Euler look-ahead point (task N-KL)

`RetainedCmpEulerCert` of Track E1 asks for the *Jeffreys* bound `J(ν_{s,z}, ν_{u₊,Z^E(u₊)}) ≤ ℓ/(2𝔏₂)`
at the exact Euler look-ahead point.  The transfer from the computed Euler point (the mixed-time test is
run at the computed point `z + (v₁-1) m̂_s^cache`) to the exact point `Z^E(u₊)` goes through
`lem:shift`(b), which is a statement about `KL(ν_{s,z} ‖ ν_{u,x'})` only (the reverse KL needs a variance
premise).  E1 uses the field `mixed` *only* through `KL ≤ J` (in `retainedCmp_point_kl_le` via
`Tests.starting_kl_le_of_jeffreys_certificates`, and in `retainedFamily_zero`), so the Jeffreys field can be
replaced by the KL bound `KL(ν_{s,z} ‖ ν_{u₊,Z^E(u₊)}) ≤ ℓ/(2𝔏₂)`.

This module proves the KL-variant of the whole E1 induction, reusing E1 for everything that does not
involve the mixed field:

* `RetainedCmpEulerCertKL` (field `mixed_kl`), `RetainedCmpEulerCert.toKL`;
* `approxAsm_starting_kl_le_of_kl` (three-point identity with a KL certificate at the base point);
* `approxAsm_point_kl_le`, `approxAsm_family_zero`, `approxAsm_family_succ_of_certs` (KL variants of
  `retainedCmp_point_kl_le`, `retainedFamily_zero`, `retainedFamily_succ_of_certs`);
* `RetainedCmpGoodPrefixKL` and `approxAsm_family_all` (**KL variant of `retainedFamily_all`**):
  `RetainedCmpGoodPrefixKL … n ⇒ RetainedCmpPrefix … n`, with the consequences
  `approxAsm_family_tested`, `approxAsm_family_certified`, `approxAsm_goodPrefixKLSet_subset_good`,
  `approxAsm_scaledCoefficient_bounds_of_goodPrefixKL`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- **The three-point KL bound with a KL certificate at the base point** (the variant of
`starting_kl_le_of_jeffreys_certificates` whose first hypothesis is the KL bound
`KL(ν_{s,z}‖ν_{u,x}) ≤ j₀`, the only form the shift lemma `lem:shift`(b) transfers). -/
theorem approxAsm_starting_kl_le_of_kl (prior : Measure E) [IsProbabilityMeasure prior]
    (s v L j0 j1 : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (hL : 0 ≤ L) (z x Δ : E)
    (hE : ‖testedMeanOffset prior s v z x‖ ^ 2 ≤ 3 * L)
    (hK0 : klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) x) ≤
      ENNReal.ofReal j0)
    (hJ1 : jeffreysDiv (Channel.posterior prior (s + Real.log v) x)
      (Channel.posterior prior (s + Real.log v) (x + Δ)) ≤ ENNReal.ofReal j1)
    (hj0 : 0 ≤ j0) (hj1 : 0 ≤ j1) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log v) (x + Δ))).toReal ≤
      j0 + j1 + 2 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt L := by
  have hv : 0 < v := by linarith
  rw [toReal_klDiv_start_auxiliary prior s v hv]
  have hKL0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK0
  have hKL1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((klDiv_le_jeffreysDiv _ _).trans hJ1)
  rw [ENNReal.toReal_ofReal hj0] at hKL0
  rw [ENNReal.toReal_ofReal hj1] at hKL1
  have hnorm := norm_le_sqrt_three_mul_of_sq_le hL hE
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm Δ (testedMeanOffset prior s v z x))
  have hscaled := mul_le_mul_of_nonneg_left hi hv.le
  have hsize := mul_le_mul_of_nonneg_left hnorm (norm_nonneg Δ)
  have hprod := mul_le_mul_of_nonneg_left hsize hv.le
  have hcap := mul_le_mul_of_nonneg_right hvhi
    (show 0 ≤ ‖Δ‖ * (Real.sqrt 3 * Real.sqrt L) by positivity)
  nlinarith only [hKL0, hKL1, hscaled, hprod, hcap]

end SqrtDiffusion.Tests

namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

/-! ### The KL-variant of the Euler certificate -/

section Certificates

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h b d1 L ℓ : ℝ)

/-- **Certificates at the starting point and at the Euler look-ahead point, with a KL mixed-time
certificate.**  As `RetainedCmpEulerCert`, except that the field `mixed` (a Jeffreys bound at the exact
Euler point) is replaced by `mixed_kl : KL(ν_{s,z} ‖ ν_{u₊,Z^E(u₊)}) ≤ ℓ/(2𝔏₂)`, which is what the
mixed-time test and the shift lemma `lem:shift`(b) give at the exact point (the reverse KL would need the
variance premise of `eq:completeness-hypotheses`). -/
structure RetainedCmpEulerCertKL (z : EuclideanSpace ℝ ι) : Prop where
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L
  exp_start : PosteriorExpMoment prior s z (1 / 32) (ℓ * d1)
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
    (eulerMap prior s (3 * h) z))) ≤ ℓ * L
  exp_euler : PosteriorExpMoment prior (s + 3 * h) (eulerMap prior s (3 * h) z) (1 / 32) (ℓ * d1)
  mean_euler : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h)
    (eulerMap prior s (3 * h) z) - Channel.posteriorMean prior s z‖ ^ 2 ≤ ℓ * L
  mixed_kl : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (eulerMap prior s (3 * h) z)) ≤
      ENNReal.ofReal (ℓ / (2 * b))

variable {s h b d1 L ℓ}

/-- The Jeffreys Euler certificate of E1 implies the KL Euler certificate (`KL ≤ J`). -/
theorem RetainedCmpEulerCert.toKL {z : EuclideanSpace ℝ ι}
    (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z) :
    RetainedCmpEulerCertKL prior s h b d1 L ℓ z :=
  ⟨hE.cov_start, hE.exp_start, hE.cov_euler, hE.exp_euler, hE.mean_euler,
    (klDiv_le_jeffreysDiv _ _).trans hE.mixed⟩

end Certificates

/-! ### The KL chain and the Euler base -/

section KLChain

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {s h b d1 L ℓ Cs cρ : ℝ}

/-- **KL variant of `retainedCmp_point_kl_le`**: `KL(ν_{s,z} ‖ ν_{u₊,y}) ≤ ℓ/𝔏₂` from the KL Euler
certificate (`mixed_kl`, `mean_euler`), the equal-time Jeffreys certificate at `y` and
`|y − Z^E(u₊)| ≤ δ`. -/
theorem approxAsm_point_kl_le {J : ℕ}
    (hS : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ) {z y : EuclideanSpace ℝ ι}
    (hE : RetainedCmpEulerCertKL prior s h b d1 L ℓ z)
    (hJ1 : jeffreysDiv (Channel.posterior prior (s + 3 * h) (eulerMap prior s (3 * h) z))
      (Channel.posterior prior (s + 3 * h) y) ≤ ENNReal.ofReal (ℓ / (4 * b)))
    (hdisp : ‖y - eulerMap prior s (3 * h) z‖ ≤ retainedTrajScaleDelta J b ℓ h L Cs cρ) :
    klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h) y) ≤
      ENNReal.ofReal (ℓ / b) := by
  have hvlo : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith [hS.step_pos])
  have hvhi : Real.exp (3 * h) ≤ 2 := hS.guards.exp_lookahead
  have hb := hS.b_pos
  have hℓ := hS.loss
  have hL3 : 0 ≤ ℓ * L / 3 := by have := hS.ellL_pos; positivity
  set x0 := eulerMap prior s (3 * h) z with hx0
  set Δ := y - x0 with hΔ
  have hy : x0 + Δ = y := by rw [hΔ]; abel
  have hE' : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z x0‖ ^ 2 ≤ 3 * (ℓ * L / 3) := by
    rw [retainedCmp_testedMeanOffset_euler]; linarith [hE.mean_euler]
  have hK0 : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) x0) ≤
        ENNReal.ofReal (ℓ / (2 * b)) := by
    simpa only [Real.log_exp] using hE.mixed_kl
  have hJ1' : jeffreysDiv (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) x0)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) (x0 + Δ)) ≤
        ENNReal.ofReal (ℓ / (4 * b)) := by
    rw [Real.log_exp, hy]; exact hJ1
  have hk := Tests.approxAsm_starting_kl_le_of_kl prior s (Real.exp (3 * h)) (ℓ * L / 3)
    (ℓ / (2 * b)) (ℓ / (4 * b)) hvlo hvhi hL3 z x0 Δ hE' hK0 hJ1' (by positivity) (by positivity)
  simp only [Real.log_exp, hy] at hk
  have hsq : 2 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt (ℓ * L / 3) = 2 * ‖Δ‖ * Real.sqrt (ℓ * L) := by
    have : Real.sqrt 3 * Real.sqrt (ℓ * L / 3) = Real.sqrt (ℓ * L) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    calc 2 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt (ℓ * L / 3)
        = 2 * ‖Δ‖ * (Real.sqrt 3 * Real.sqrt (ℓ * L / 3)) := by ring
      _ = _ := by rw [this]
  have hcross := retainedCmp_cross_guard hS
  have h1 : 2 * ‖Δ‖ * Real.sqrt (ℓ * L) ≤ 2 * retainedTrajScaleDelta J b ℓ h L Cs cρ *
      Real.sqrt (ℓ * L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdisp (by norm_num)) (Real.sqrt_nonneg _)
  have h2 : 2 * retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L) ≤
      2 * (ℓ / (32 * b)) := by
    calc _ = 2 * (retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by norm_num)
  have hsum : ℓ / (2 * b) + ℓ / (4 * b) + 2 * (ℓ / (32 * b)) ≤ ℓ / b := by
    have : ℓ / (2 * b) + ℓ / (4 * b) + 2 * (ℓ / (32 * b)) = (13 / 16) * (ℓ / b) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ ℓ / b := by positivity
    nlinarith
  have hreal : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) y)).toReal ≤ ℓ / b := by
    refine hk.trans ?_
    rw [hsq]
    linarith
  rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z y)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **KL variant of `retainedFamily_zero`** (the Euler base): the Euler look-ahead family is tested, from
the KL Euler certificate. -/
theorem approxAsm_family_zero {hN : 0 < N} {x : Fin (M + 1) → ℝ}
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    {z : EuclideanSpace ℝ ι} (hE : RetainedCmpEulerCertKL prior s h b d1 L ℓ z) (i : Fin M) :
    RetainedCmpTested prior hN s h Cs cρ x i z (retainedCmpEulerField prior s z) 0 b d1 L ℓ := by
  have hpt : ∀ q, retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z
      (retainedCmpEulerField prior s z) 0 q = eulerMap prior s (3 * h) z :=
    fun q => retainedCmp_eulerField_auxPoint prior hN s x h Cs _ i z q
  have hb := hS.b_pos
  have hℓ : 0 ≤ ℓ := by linarith [hS.loss]
  refine retainedCmp_tested_of_points prior hS hE.cov_start hE.exp_start
    (fun q => by rw [hpt q]; exact hE.cov_euler) (fun q => by rw [hpt q]; exact hE.exp_euler)
    (fun q => ?_) (fun q => ?_)
  · rw [retainedCmp_disp_eq, hpt q, sub_self, norm_zero]
    exact hS.delta_nonneg
  · rw [hpt q]
    exact hE.mixed_kl.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))

variable [DecidableEq ι]
variable {hN : 0 < N} {x : Fin (M + 1) → ℝ} {z : EuclideanSpace ℝ ι} {n : ℕ}

/-- **KL variant of `retainedFamily_succ_of_certs`** (the induction step). -/
theorem approxAsm_family_succ_of_certs (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ)
    (hE : RetainedCmpEulerCertKL prior s h b d1 L ℓ z) (i : Fin M)
    (hpts : ∀ q : Fin (N + 1) × Bool, RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) n q)) :
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) n b d1 L ℓ := by
  have hdisp : ∀ q, ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) n q)‖ ≤
      retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := fun q =>
    retainedCmp_aux_displacement_norm_le prior hS i z (Channel.posteriorMean prior) n q
      (retainedCmp_prefixCoefficient_norm_le prior hm hS hc1 hpre hE.cov_start i q.1)
  refine retainedCmp_tested_of_points prior hS hE.cov_start hE.exp_start
    (fun q => (hpts q).cov) (fun q => (hpts q).exp) hdisp (fun q => ?_)
  refine approxAsm_point_kl_le prior hS hE (hpts q).equal_time ?_
  have := hdisp q
  rwa [retainedCmp_disp_eq] at this

end KLChain

/-! ### The KL good prefix and the assembled induction -/

section GoodPrefixKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι) (n : ℕ)
  (b d1 L ℓ : ℝ)

/-- **The good prefix with a KL Euler certificate** (`RetainedCmpGoodPrefix` with `RetainedCmpEulerCertKL`
in place of `RetainedCmpEulerCert`). -/
structure RetainedCmpGoodPrefixKL : Prop where
  euler : RetainedCmpEulerCertKL prior s h b d1 L ℓ z
  points : ∀ j < n, ∀ (i : Fin M) (q : Fin (N + 1) × Bool),
    RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) j q)

variable {hN s h Cs cρ x z n b d1 L ℓ}

/-- The Jeffreys good prefix of E1 is a KL good prefix. -/
theorem RetainedCmpGoodPrefix.toKL (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z n b d1 L ℓ) :
    RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z n b d1 L ℓ :=
  ⟨hg.euler.toKL prior, hg.points⟩

theorem RetainedCmpGoodPrefixKL.mono {m : ℕ} (hmn : m ≤ n)
    (hg : RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z n b d1 L ℓ) :
    RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z m b d1 L ℓ :=
  ⟨hg.euler, fun j hj => hg.points j (by omega)⟩

/-- The KL good prefix is closed under adding the certificates of the next round. -/
theorem RetainedCmpGoodPrefixKL.succ
    (hg : RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z n b d1 L ℓ)
    (hn : ∀ (i : Fin M) (q : Fin (N + 1) × Bool), RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) n q)) :
    RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z (n + 1) b d1 L ℓ :=
  ⟨hg.euler, fun j hj i q => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hg.points j hj i q
    · exact hn i q⟩

/-- **The assembled induction, KL variant of `retainedFamily_all`**: the KL good prefix of length `n`
certifies the Euler family and the families `0, …, n-1` at every subinterval. -/
theorem approxAsm_family_all (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) :
    ∀ n : ℕ, RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z n b d1 L ℓ →
      RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ := by
  intro n
  induction n with
  | zero =>
    intro hg
    exact ⟨fun i => approxAsm_family_zero prior hS hg.euler i, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro hg
    have hpre := ih (hg.mono prior (Nat.le_succ n))
    exact hpre.succ prior (fun i =>
      approxAsm_family_succ_of_certs prior hm hS hc1 hpre hg.euler i
        (hg.points n (Nat.lt_succ_self n) i))

/-- Every family `j < n` is tested under the KL good prefix of length `n`. -/
theorem approxAsm_family_tested (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hg : RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z n b d1 L ℓ) {j : ℕ} (hj : j < n)
    (i : Fin M) :
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) j b d1 L ℓ :=
  (approxAsm_family_all prior hm hS hc1 n hg).family j hj i

/-- **`RetainedCmpCertified … k` for every `k ≤ K`** from the KL good prefix of length `K + 1`. -/
theorem approxAsm_family_certified (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {K : ℕ}
    (hg : RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z (K + 1) b d1 L ℓ) {k : ℕ} (hk : k ≤ K) :
    RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ :=
  ((approxAsm_family_all prior hm hS hc1 (K + 1) hg).mono prior
    (by omega : k + 1 ≤ K + 1)).toCertified prior

/-- The good set of the next-update package contains the set of starting points with a KL good prefix. -/
theorem approxAsm_goodPrefixKLSet_subset_good (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (k : ℕ) :
    {z | RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z (k + 1) b d1 L ℓ} ⊆
      retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ :=
  fun _ hz => approxAsm_family_certified prior hm hS hc1 hz le_rfl

/-- The four scaled-coefficient bounds of `eq:scaled-coefficient-bounds` for the update `k + 1`, from the
KL good prefix. -/
theorem approxAsm_scaledCoefficient_bounds_of_goodPrefixKL (hp : MemLp id 2 prior)
    (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {k : ℕ}
    (hg : RetainedCmpGoodPrefixKL prior hN s h Cs cρ x z (k + 1) b d1 L ℓ) (i : Fin M)
    (r : Fin (N + 1)) :
    ‖retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ≤
        retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ ∧
      Real.sqrt (clmFrobeniusSq (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
        (k + 1) i r z)) ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          ((10 / 3) * retainedTrajScaleHullCov ℓ L) ∧
      |⟪z - Channel.posteriorMean prior s z,
          retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
          Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
            (k + 1) i r z)| ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ ∧
      ∀ v : EuclideanSpace ℝ ι,
        ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ ^ 2 ≤
          retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ *
            ⟪Channel.posteriorCovariance prior s z v, v⟫ :=
  retainedCmp_scaledCoefficient_bounds prior hm hS hc1
    (approxAsm_family_certified prior hm hS hc1 hg le_rfl) hp hℓ i r

end GoodPrefixKL

end SqrtDiffusion.RetainedComparison
