import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateRows
import SqrtDiffusion.Algorithm.RetainedComparison.AuxDomination
import SqrtDiffusion.Posterior.OperatorTraceFrobenius
import SqrtDiffusion.Predictor.PicardInjectivity

/-!
# Nodal bounds of the retained exact-score iterates (Track E2, part 2)

Source: `lem:scaled-coefficient-bounds` (snapshot 3632, `eq:trace-identity`, `eq:trace-bound`,
`eq:iterate-displacement-jacobian`) and the proof of `prop:approximate-exact-counterpart`
(snapshot 4398-4480), for the retained exact-score iterates at the real nodes `u_{ι,j}`.

Under `RetainedCmpCertified … k` (the certificates through the family `k`, hypotheses, no execution
record) and the scale structure `RetainedTrajectoryScale`, for every row `r ≤ k + 1`:

* `retainedCmp_nodeField_norm_le`: `|ζ^{[r]}| ≤ Node`;
* `retainedCmp_jacobian_opDev`, `retainedCmp_jacobian_frobDev`: `‖D_zZ^{[r]} − I‖ ≤ OpDev`,
  `|D_zZ^{[r]} − I − (v−1)C_s|_F ≤ FrobDev` (finite-row analogue of the log-free Jacobian bounds);
* `retainedCmp_fieldDeriv_frob_le`: `|D_zζ^{[r]}|_F ≤ (10/3) L_hull`;
* `retainedCmp_perturbation_succ_norm_le`, `…_frob_le`: `|Z^{[r+1]}_u − Z^E(u)| ≤ Λ_lf Node (u−s)` and
  its Frobenius derivative;
* `retainedCmp_traceData_le`: `|T^{[r]}| ≤ Trace` (the explicit terms of `eq:trace-identity`).

All constants are the explicit quantities of `RetainedTrajectoryScale` (no `≲_log`).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Scalar

/-- An operator-norm bound turns a directional mean bound `⟪ζ,ζ⟫² ≤ W ⟪Cζ,ζ⟫` into
`‖ζ‖² ≤ W ‖C‖`. -/
theorem retainedCmp_sq_norm_le_of_directional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ζ : E) (C : E →L[ℝ] E) {W : ℝ} (hW : 0 ≤ W)
    (hζ : ⟪ζ, ζ⟫ ^ 2 ≤ W * ⟪C ζ, ζ⟫) : ‖ζ‖ ^ 2 ≤ W * ‖C‖ := by
  by_cases h0 : ‖ζ‖ = 0
  · rw [h0]; simp; positivity
  have hpos : 0 < ‖ζ‖ ^ 2 := by positivity
  have h1 : ⟪C ζ, ζ⟫ ≤ ‖C‖ * ‖ζ‖ ^ 2 := by
    calc ⟪C ζ, ζ⟫ ≤ ‖C ζ‖ * ‖ζ‖ := real_inner_le_norm _ _
      _ ≤ (‖C‖ * ‖ζ‖) * ‖ζ‖ := mul_le_mul_of_nonneg_right (C.le_opNorm ζ) (norm_nonneg _)
      _ = ‖C‖ * ‖ζ‖ ^ 2 := by ring
  have h2 : ⟪ζ, ζ⟫ = ‖ζ‖ ^ 2 := real_inner_self_eq_norm_sq ζ
  rw [h2] at hζ
  have h3 : (‖ζ‖ ^ 2) ^ 2 ≤ (W * ‖C‖) * ‖ζ‖ ^ 2 := by
    calc (‖ζ‖ ^ 2) ^ 2 ≤ W * ⟪C ζ, ζ⟫ := hζ
      _ ≤ W * (‖C‖ * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hW
      _ = (W * ‖C‖) * ‖ζ‖ ^ 2 := by ring
  nlinarith

end Scalar


section Jacobian

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ}

/-- **Finite-horizon operator-norm Jacobian bound, log-free** (only the covariance rows `r < K` are
needed): the finite-row analogue of `retainedCmp_jacobian_sub_one_le_logFree`. -/
theorem retainedCmp_jacobian_sub_one_le_logFree_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hm : RetainedMeshHyp s h x) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) {L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hCs : ‖C s z‖ ≤ L) (K : ℕ)
    (hC : ∀ r < K, ∀ p : Fin M × Fin (N + 1),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F r (retainedPicardNode hN x p))‖ ≤ L)
    (hκ : retainedOperatorConstantLogFree N h * h * L < 1) (k : ℕ) (hk : k ≤ K) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedJacobian hN s x z F C k u - 1‖ ≤
        ((Real.exp h - 1) * L + retainedOperatorConstantLogFree N h * h * L * (1 + Real.exp h)) /
          (1 - retainedOperatorConstantLogFree N h * h * L) :=
  norm_picardJacobian_sub_one_le_finite (retainedPicardNode hN x) (retainedCoeff hN s x) s h z F C
    hh (retainedOperatorConstantLogFree_nonneg N h) hL (retainedPicardNode_mem hN hm)
    (fun v B hB hv u hu => retainedCmp_linOp_bound_logFree hm v B hB hv hu) hCs K
    (fun r hr p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hC r hr p) hκ k hk

/-- Monotonicity of the operator-deviation bound in the operator constant. -/
theorem retainedCmp_opDev_mono {Λ₁ Λ₂ h L : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ : Λ₁ ≤ Λ₂) (hh : 0 ≤ h)
    (hL : 0 ≤ L) (hκ : Λ₂ * h * L < 1) :
    ((Real.exp h - 1) * L + Λ₁ * h * L * (1 + Real.exp h)) / (1 - Λ₁ * h * L) ≤
      ((Real.exp h - 1) * L + Λ₂ * h * L * (1 + Real.exp h)) / (1 - Λ₂ * h * L) := by
  have he : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hE : 0 ≤ 1 + Real.exp h := by have := Real.exp_pos h; linarith
  have hhL : 0 ≤ h * L := mul_nonneg hh hL
  apply div_le_div₀
  · have : 0 ≤ Λ₂ := hΛ₁.trans hΛ
    have : 0 ≤ Λ₂ * h * L * (1 + Real.exp h) := by positivity
    nlinarith [mul_nonneg he hL]
  · have := mul_le_mul_of_nonneg_right hΛ hhL
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hhL) hE]
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right hΛ hhL]

end Jacobian

section ScaleAux

variable {N : ℕ} {h b d1 L ℓ Cs cρ : ℝ}
variable (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
include hS

theorem retainedCmp_logFree_le_kop : retainedOperatorConstantLogFree N h ≤
    retainedTrajScaleKop (N + 1) h := by
  have := retainedTrajScale_logfree_le_kop hS.nodes h
  unfold retainedOperatorConstantLogFree
  simpa [retainedTrajScaleLam] using this

theorem retainedCmp_logFree_kappa_lt : retainedOperatorConstantLogFree N h * h *
    retainedTrajScaleHullCov ℓ L < 1 := by
  have h1 := retainedCmp_logFree_le_kop hS
  have h2 := hS.kappa_le_sixteenth
  have hh := hS.step_pos
  have hH : 0 ≤ retainedTrajScaleHullCov ℓ L := hS.hullCov_nonneg
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hh.le) hH
  linarith

theorem retainedCmp_ellL_le_hullCov : ℓ * L ≤ retainedTrajScaleHullCov ℓ L := by
  unfold retainedTrajScaleHullCov
  have := hS.ellL_pos
  linarith

end ScaleAux

section Nodal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ}
variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z : EuclideanSpace ℝ ι} {k : ℕ}
  (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ)

include hm hS hc1 hcert

/-- The Frobenius norm of the posterior covariance along the row `r ≤ k + 1`, at a node. -/
theorem retainedCmp_cov_frob {r : ℕ} (hr : r ≤ k + 1) (i : Fin M) (j : Fin (N + 1)) :
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (retainedNode hN x i j)
      (retainedCmpPicard prior hN s x r (retainedNode hN x i j) z))) ≤
      retainedTrajScaleHullCov ℓ L := by
  have := (retainedCmp_row prior hm hS hc1 hcert hr i j).cov
  rw [clmFrobeniusSq_posteriorCovariance]
  exact this

theorem retainedCmp_cov_op {r : ℕ} (hr : r ≤ k + 1) (i : Fin M) (j : Fin (N + 1)) :
    ‖Channel.posteriorCovariance prior (retainedNode hN x i j)
      (retainedCmpPicard prior hN s x r (retainedNode hN x i j) z)‖ ≤
      retainedTrajScaleHullCov ℓ L :=
  (norm_le_sqrt_clmFrobeniusSq _).trans (retainedCmp_cov_frob prior hm hS hc1 hcert hr i j)

/-- The covariance at the starting point, in Frobenius norm. -/
theorem retainedCmp_start_cov_frob :
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) ≤ ℓ * L := by
  have := hcert.start_cov prior hm
  rw [clmFrobeniusSq_posteriorCovariance]
  exact this

theorem retainedCmp_start_cov_op : ‖Channel.posteriorCovariance prior s z‖ ≤ ℓ * L :=
  (norm_le_sqrt_clmFrobeniusSq _).trans (retainedCmp_start_cov_frob prior hm hS hc1 hcert)

/-- **The centered nodal data of the row `r ≤ k + 1`:** `|ζ^{[r]}_{u_{ι,j}}| ≤ Node`. -/
theorem retainedCmp_nodeField_norm_le {r : ℕ} (hr : r ≤ k + 1) (i : Fin M) (j : Fin (N + 1)) :
    ‖retainedCmpField prior hN s x r (retainedNode hN x i j) z‖ ≤
      retainedTrajScaleNode (N + 1) b ℓ L := by
  have hrow := retainedCmp_row prior hm hS hc1 hcert hr i j
  set ζ := retainedCmpField prior hN s x r (retainedNode hN x i j) z with hζ
  have hmean := hrow.mean ζ
  have hmem := retainedNode_mem (hN := hN) hm i j
  have hu1 : retainedNode hN x i j - s ≤ h := by
    have := (retainedTraj_time_bounds hm hmem).2
    linarith
  have hu0 : 0 ≤ retainedNode hN x i j - s := by
    have := (retainedTraj_time_bounds hm hmem).1
    linarith
  have hexp2 : Real.exp (retainedNode hN x i j - s) ^ 2 ≤ 4 := by
    have h1 : Real.exp (retainedNode hN x i j - s) ≤ 2 :=
      (Real.exp_le_exp.mpr hu1).trans hS.exp_h_le_two
    have h2 := Real.exp_pos (retainedNode hN x i j - s)
    nlinarith
  have hM0 : 0 ≤ 64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ := by
    have := hS.Q_nonneg
    have := one_le_interpolationRemainderConstant_two
    positivity
  have hmean' : ⟪ζ, ζ⟫ ^ 2 ≤ (4 * (64 * interpolationRemainderConstant 2 *
      retainedTrajScaleQ (N + 1) b ℓ)) * ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫ := by
    refine hmean.trans ?_
    have hV : 0 ≤ ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫ :=
      Channel.posteriorCovariance_nonneg prior s z ζ
    calc Real.exp (retainedNode hN x i j - s) ^ 2 *
          ((64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) *
            ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫)
        ≤ 4 * ((64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) *
            ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫) :=
          mul_le_mul_of_nonneg_right hexp2 (mul_nonneg hM0 hV)
      _ = _ := by ring
  have hsq := retainedCmp_sq_norm_le_of_directional ζ (Channel.posteriorCovariance prior s z)
    (by positivity) hmean'
  have hC := retainedCmp_start_cov_op prior hm hS hc1 hcert
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  have hsq' : ‖ζ‖ ^ 2 ≤ retainedTrajScaleNode (N + 1) b ℓ L ^ 2 := by
    rw [hS.node_sq]
    calc ‖ζ‖ ^ 2 ≤ (4 * (64 * interpolationRemainderConstant 2 *
        retainedTrajScaleQ (N + 1) b ℓ)) * ‖Channel.posteriorCovariance prior s z‖ := hsq
      _ ≤ (4 * (64 * interpolationRemainderConstant 2 *
        retainedTrajScaleQ (N + 1) b ℓ)) * (ℓ * L) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by ring
  nlinarith [norm_nonneg ζ]



/-- **Operator-norm deviation of the iterate Jacobians:** for `r ≤ k + 1` and `u ∈ [s, s+h]`,
`‖D_zZ^{[r]}_u − I‖ ≤ OpDev` (`≤ 1/3`). -/
theorem retainedCmp_jacobian_opDev {r : ℕ} (hr : r ≤ k + 1) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖retainedCmpJacobian prior hN s x r u z - 1‖ ≤ retainedTrajScaleOpDev (N + 1) h ℓ L := by
  have hh := hS.step_pos
  have hH : 0 ≤ retainedTrajScaleHullCov ℓ L := hS.hullCov_nonneg
  have hκ := retainedCmp_logFree_kappa_lt hS
  have hb := retainedCmp_jacobian_sub_one_le_logFree_finite (hN := hN) hm z
    (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) hh.le hH
    ((retainedCmp_start_cov_op prior hm hS hc1 hcert).trans
      (retainedCmp_ellL_le_hullCov hS)) (k + 1)
    (fun r' hr' p => retainedCmp_cov_op prior hm hS hc1 hcert (by omega) p.1 p.2) hκ r hr u hu
  refine hb.trans ?_
  unfold retainedTrajScaleOpDev
  exact retainedCmp_opDev_mono (retainedOperatorConstantLogFree_nonneg N h)
    (retainedCmp_logFree_le_kop hS) hh.le hH (by
      have := hS.kappa_le_sixteenth
      linarith)

/-- **Frobenius deviation of the iterate Jacobians from the Euler Jacobian:** for `r ≤ k + 1` and
`u ∈ [s, s+h]`, `|D_zZ^{[r]}_u − (I + (e^{u−s} − 1) C_s)|_F ≤ FrobDev`. -/
theorem retainedCmp_jacobian_frobDev {r : ℕ} (hr : r ≤ k + 1) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq (retainedCmpJacobian prior hN s x r u z -
      (1 + (Real.exp (u - s) - 1) • Channel.posteriorCovariance prior s z))) ≤
      retainedTrajScaleFrobDev (N + 1) h ℓ L := by
  have hh := hS.step_pos
  have hH : 0 ≤ retainedTrajScaleHullCov ℓ L := hS.hullCov_nonneg
  have hκ := retainedCmp_logFree_kappa_lt hS
  have hs0 := (retainedCmp_ellL_le_hullCov hS)
  have hb := retainedCmp_jacobian_frobenius_sub_euler_le_logFree (hN := hN) hm z
    (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) (k + 1) hh.le hH hH
    ((retainedCmp_start_cov_op prior hm hS hc1 hcert).trans hs0)
    ((retainedCmp_start_cov_frob prior hm hS hc1 hcert).trans hs0)
    (fun r' hr' p => retainedCmp_cov_op prior hm hS hc1 hcert (by omega) p.1 p.2)
    (fun r' hr' p => retainedCmp_cov_frob prior hm hS hc1 hcert (by omega) p.1 p.2) hκ r hr u hu
  refine hb.trans ?_
  have hΛ := retainedCmp_logFree_le_kop hS
  have hΛ0 := retainedOperatorConstantLogFree_nonneg N h
  have hκ2 : retainedTrajScaleKop (N + 1) h * h * retainedTrajScaleHullCov ℓ L ≤ 1 / 16 :=
    hS.kappa_le_sixteenth
  have hmono := retainedCmp_opDev_mono hΛ0 hΛ hh.le hH (by linarith)
  unfold retainedTrajScaleFrobDev
  have hD0 : 0 ≤ ((Real.exp h - 1) * retainedTrajScaleHullCov ℓ L +
      retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L * (1 + Real.exp h)) /
        (1 - retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L) := by
    have he : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
    have hE : 0 ≤ 1 + Real.exp h := by have := Real.exp_pos h; linarith
    apply div_nonneg
    · have : 0 ≤ retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L *
        (1 + Real.exp h) := by positivity
      nlinarith [mul_nonneg he hH]
    · linarith
  have hK0 : 0 ≤ retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L := by
    positivity
  have hmain : retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L *
      (1 + ((Real.exp h - 1) * retainedTrajScaleHullCov ℓ L +
        retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L * (1 + Real.exp h)) /
          (1 - retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L) +
        Real.exp h) ≤
      retainedTrajScaleKop (N + 1) h * h * retainedTrajScaleHullCov ℓ L *
        (1 + retainedTrajScaleOpDev (N + 1) h ℓ L + Real.exp h) := by
    unfold retainedTrajScaleOpDev
    have ha : retainedOperatorConstantLogFree N h * h * retainedTrajScaleHullCov ℓ L ≤
        retainedTrajScaleKop (N + 1) h * h * retainedTrajScaleHullCov ℓ L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hh.le) hH
    refine mul_le_mul ha ?_ (by linarith [Real.exp_pos h]) hS.kappa_nonneg
    linarith
  exact hmain

end Nodal




section ScalarTrace

/-- `e^τ/(e^τ − 1) ≤ 2/τ` for `0 < τ ≤ 1`. -/
theorem retainedCmp_exp_div_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    Real.exp τ / (Real.exp τ - 1) ≤ 2 / τ := by
  have h1 : τ + 1 ≤ Real.exp τ := Real.add_one_le_exp τ
  have hpos : 0 < Real.exp τ - 1 := by linarith
  rw [div_le_div_iff₀ hpos hτ]
  nlinarith [Real.exp_pos τ]

/-- `(e^τ − 1)/(2e^τ) ≤ τ/2` for `τ ≥ 0`. -/
theorem retainedCmp_exp_sub_div_le (τ : ℝ) :
    (Real.exp τ - 1) / (2 * Real.exp τ) ≤ τ / 2 := by
  have h1 : -τ + 1 ≤ Real.exp (-τ) := Real.add_one_le_exp (-τ)
  have hv := Real.exp_pos τ
  have hmul : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hv.le]

theorem retainedCmp_log_four_le : Real.log 4 ≤ 7 / 5 := by
  have h2 := Real.log_two_lt_d9
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]
  norm_num at h2
  linarith

/-- The Jeffreys term of `eq:trace-identity`. -/
theorem retainedCmp_trace_jeffreys_term {τ h Q Dbar C ℓ J : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h)
    (hτ1 : τ ≤ 1) (hQ : 0 ≤ Q) (hh : 0 < h) (hℓ : 16 * C + 1 ≤ ℓ)
    (hε : 3584 * (1440 * h ^ 2 * Dbar) ^ 2 ≤ 32 * C * Q) (hJ0 : 0 ≤ J)
    (hJ : J ≤ (2 / 3) * (τ / h) * Q + 1792 * (17 * τ * h * Dbar / (1 / 80)) ^ 2) :
    Real.exp τ / (Real.exp τ - 1) * J ≤ 2 * ℓ * Q / h := by
  have hdiv := retainedCmp_exp_div_le hτ hτ1
  have hB1 : (2 / τ) * ((2 / 3) * (τ / h) * Q + 1792 * (17 * τ * h * Dbar / (1 / 80)) ^ 2) ≤
      2 * ℓ * Q / h := by
    have e1 : (2 / τ) * ((2 / 3) * (τ / h) * Q) = (4 / 3) * Q / h := by field_simp; ring
    have e2 : (2 / τ) * (1792 * (17 * τ * h * Dbar / (1 / 80)) ^ 2) =
        3584 * 1360 ^ 2 * τ * h ^ 2 * Dbar ^ 2 := by field_simp; ring
    rw [mul_add, e1, e2]
    have hkey : 3584 * 1360 ^ 2 * τ * h ^ 2 * Dbar ^ 2 ≤ 32 * C * Q / h := by
      rw [le_div_iff₀ hh]
      have h3 : 3584 * 1360 ^ 2 * τ * h ^ 2 * Dbar ^ 2 * h ≤
          3584 * (1440 * h ^ 2 * Dbar) ^ 2 := by
        have h4 : 3584 * 1360 ^ 2 * τ * h ^ 2 * Dbar ^ 2 * h ≤
            3584 * 1360 ^ 2 * h * h ^ 2 * Dbar ^ 2 * h := by
          have : 0 ≤ 3584 * 1360 ^ 2 * h ^ 2 * Dbar ^ 2 * h := by positivity
          nlinarith
        refine h4.trans ?_
        have h5 : 0 ≤ h ^ 4 * Dbar ^ 2 := by positivity
        nlinarith
      exact h3.trans hε
    have : (4 / 3) * Q / h + 32 * C * Q / h ≤ 2 * ℓ * Q / h := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hh.le
      nlinarith
    linarith
  have hdiv0 : 0 ≤ Real.exp τ / (Real.exp τ - 1) := by
    have h1 : τ + 1 ≤ Real.exp τ := Real.add_one_le_exp τ
    exact div_nonneg (Real.exp_pos τ).le (by linarith)
  calc Real.exp τ / (Real.exp τ - 1) * J ≤ (2 / τ) * J := mul_le_mul_of_nonneg_right hdiv hJ0
    _ ≤ (2 / τ) * ((2 / 3) * (τ / h) * Q + 1792 * (17 * τ * h * Dbar / (1 / 80)) ^ 2) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ _ := hB1

/-- The covariance-trace term of `eq:trace-identity`. -/
theorem retainedCmp_trace_cov_term {τ h Dbar trCu trCs : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h)
    (hv2 : Real.exp τ ≤ 2) (hh : 0 < h) (hDb : 1 ≤ Dbar)
    (hcu0 : 0 ≤ trCu) (hcu : trCu ≤ Real.exp τ ^ 2 * (160 * (Dbar + Real.log 4)))
    (hcs0 : 0 ≤ trCs) (hcs : trCs ≤ 80 * Dbar) :
    |(Real.exp τ - 1) / (2 * Real.exp τ) * (trCu + Real.exp τ ^ 2 * trCs)| ≤ 1000 * h * Dbar := by
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ.le
  have hvpos : 0 < Real.exp τ := Real.exp_pos τ
  have hc0 : 0 ≤ (Real.exp τ - 1) / (2 * Real.exp τ) :=
    div_nonneg (by linarith) (by positivity)
  rw [abs_of_nonneg (mul_nonneg hc0 (add_nonneg hcu0 (mul_nonneg (sq_nonneg _) hcs0)))]
  have hv4 : Real.exp τ ^ 2 ≤ 4 := by nlinarith
  have hlog := retainedCmp_log_four_le
  have hsum : trCu + Real.exp τ ^ 2 * trCs ≤ 1856 * Dbar := by
    have h1 : trCu ≤ 4 * (160 * (Dbar + Real.log 4)) := by
      refine hcu.trans ?_
      exact mul_le_mul_of_nonneg_right hv4
        (mul_nonneg (by norm_num) (add_nonneg (by linarith) (Real.log_nonneg (by norm_num))))
    have h2 : Real.exp τ ^ 2 * trCs ≤ 4 * (80 * Dbar) :=
      mul_le_mul hv4 hcs hcs0 (by norm_num)
    linarith
  calc (Real.exp τ - 1) / (2 * Real.exp τ) * (trCu + Real.exp τ ^ 2 * trCs)
      ≤ (τ / 2) * (1856 * Dbar) :=
        mul_le_mul (retainedCmp_exp_sub_div_le τ) hsum
          (add_nonneg hcu0 (mul_nonneg (sq_nonneg _) hcs0)) (by linarith)
    _ ≤ (h / 2) * (1856 * Dbar) := by gcongr
    _ ≤ 1000 * h * Dbar := by nlinarith [mul_nonneg hh.le (by linarith : (0:ℝ) ≤ Dbar)]

/-- **The explicit scalar bound of the trace data** (`eq:trace-bound`): the five terms of
`eq:trace-identity` are bounded by the five terms of `retainedTrajScaleTrace`. -/
theorem retainedCmp_traceTerms_le {τ h Q Dbar Nd Λ Kop C ℓ Lh FD J ζ2 dz trCu trCs trI : ℝ}
    (hτ : 0 < τ) (hτh : τ ≤ h) (hv2 : Real.exp τ ≤ 2) (hτ1 : τ ≤ 1) (hQ : 0 ≤ Q)
    (hDb : 1 ≤ Dbar) (hh : 0 < h) (hℓ : 16 * C + 1 ≤ ℓ)
    (hε : 3584 * (1440 * h ^ 2 * Dbar) ^ 2 ≤ 32 * C * Q)
    (hJ0 : 0 ≤ J) (hJ : J ≤ (2 / 3) * (τ / h) * Q + 1792 * (17 * τ * h * Dbar / (1 / 80)) ^ 2)
    (hζ0 : 0 ≤ ζ2) (hζ : ζ2 ≤ Nd ^ 2) (hdz : |dz| ≤ Λ * Nd * τ * Nd) (hΛ : Λ ≤ Kop)
    (hcu0 : 0 ≤ trCu) (hcu : trCu ≤ Real.exp τ ^ 2 * (160 * (Dbar + Real.log 4)))
    (hcs0 : 0 ≤ trCs) (hcs : trCs ≤ 80 * Dbar) (hI : |trI| ≤ Lh * (2 * h * Lh + FD)) :
    |Real.exp τ / (Real.exp τ - 1) * J + (Real.exp τ + 1) / (2 * Real.exp τ) * ζ2 -
        Real.exp τ / (Real.exp τ - 1) * dz -
        (Real.exp τ - 1) / (2 * Real.exp τ) * (trCu + Real.exp τ ^ 2 * trCs) - trI| ≤
      2 * ℓ * Q / h + Nd ^ 2 + 2 * Kop * Nd ^ 2 + 1000 * h * Dbar +
        Lh * (2 * h * Lh + FD) := by
  have hv1 : 1 ≤ Real.exp τ := Real.one_le_exp hτ.le
  have hvpos : 0 < Real.exp τ := Real.exp_pos τ
  have hv1' : τ + 1 ≤ Real.exp τ := Real.add_one_le_exp τ
  have hdiv := retainedCmp_exp_div_le hτ hτ1
  have hdiv0 : 0 ≤ Real.exp τ / (Real.exp τ - 1) := div_nonneg hvpos.le (by linarith)
  have ht1 := retainedCmp_trace_jeffreys_term hτ hτh hτ1 hQ hh hℓ hε hJ0 hJ
  have ht1' : 0 ≤ Real.exp τ / (Real.exp τ - 1) * J := mul_nonneg hdiv0 hJ0
  have ht2 : (Real.exp τ + 1) / (2 * Real.exp τ) * ζ2 ≤ Nd ^ 2 := by
    have : (Real.exp τ + 1) / (2 * Real.exp τ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc _ ≤ 1 * ζ2 := mul_le_mul_of_nonneg_right this hζ0
      _ ≤ Nd ^ 2 := by linarith
  have ht2' : 0 ≤ (Real.exp τ + 1) / (2 * Real.exp τ) * ζ2 := by positivity
  have ht3 : |Real.exp τ / (Real.exp τ - 1) * dz| ≤ 2 * Kop * Nd ^ 2 := by
    rw [abs_mul, abs_of_nonneg hdiv0]
    calc Real.exp τ / (Real.exp τ - 1) * |dz| ≤ (2 / τ) * (Λ * Nd * τ * Nd) :=
          mul_le_mul hdiv hdz (abs_nonneg _) (by positivity)
      _ = 2 * Λ * Nd ^ 2 := by field_simp
      _ ≤ 2 * Kop * Nd ^ 2 := by nlinarith [sq_nonneg Nd]
  have ht4 := retainedCmp_trace_cov_term hτ hτh hv2 hh hDb hcu0 hcu hcs0 hcs
  have hI' := abs_le.mp hI
  have ht3' := abs_le.mp ht3
  have ht4' := abs_le.mp ht4
  rw [abs_le]
  constructor <;> linarith [ht3'.1, ht3'.2, ht4'.1, ht4'.2]

end ScalarTrace

section Correction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ}

/-- The flattening of operator-valued data commutes with the retained correction. -/
theorem retainedCmp_clmFlat_correction (D : Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (u : ℝ) :
    clmFlat (retainedCorrection hN s x D u) =
      retainedCorrection hN s x (fun i j => clmFlat (D i j)) u := by
  rw [retainedCorrection_eq_linForm, retainedCorrection_eq_linForm]
  simp only [retainedCmpLinForm, map_sum, map_smul]

/-- **Frobenius bound of the retained correction applied to operator-valued data** (log-free). -/
theorem retainedCmp_frob_correction_le (hm : RetainedMeshHyp s h x)
    (D : Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) {B : ℝ}
    (hD : ∀ i j, Real.sqrt (clmFrobeniusSq (D i j)) ≤ B) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq (retainedCorrection hN s x D u)) ≤
      retainedOperatorConstantLogFree N h * B * (u - s) := by
  rw [← norm_clmFlat, retainedCmp_clmFlat_correction]
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hD ⟨0, hm.pos⟩ 0)
  exact norm_retainedCorrection_le_logFree hN hm _ (B := B) (fun k =>
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by rw [norm_clmFlat]; exact hD k j) hu

end Correction

section Nodal2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ}
variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z : EuclideanSpace ℝ ι} {k : ℕ}
  (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ)

include hm hS hc1 hcert

/-- **Frobenius norm of the derivative of the centered nodal data** (`D_zζ^{[r]} = C_u D_zZ^{[r]} − v C_s`):
`|D_zζ^{[r]}|_F ≤ (10/3) L_hull` at the nodes, `r ≤ k + 1`. -/
theorem retainedCmp_fieldDeriv_frob_le {r : ℕ} (hr : r ≤ k + 1) (i : Fin M) (j : Fin (N + 1)) :
    Real.sqrt (clmFrobeniusSq (retainedCmpFieldDeriv prior hN s x r (retainedNode hN x i j) z)) ≤
      (10 / 3) * retainedTrajScaleHullCov ℓ L := by
  have hmem : retainedNode hN x i j ∈ Icc s (s + h) := retainedPicardNode_mem hN hm (i, j)
  have hJ := retainedCmp_jacobian_opDev prior hm hS hc1 hcert hr hmem
  have hop := hS.opDev_le
  have h1 := retainedCmpFieldDeriv_frobenius_le prior hN s x r (retainedNode hN x i j) z
    (retainedCmp_cov_frob prior hm hS hc1 hcert hr i j)
    (retainedCmp_start_cov_frob prior hm hS hc1 hcert) hJ
  have hsL := retainedCmp_ellL_le_hullCov hS
  have hH : 0 ≤ retainedTrajScaleHullCov ℓ L := hS.hullCov_nonneg
  have hexp : Real.exp (retainedNode hN x i j - s) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [hmem.2])).trans hS.exp_h_le_two
  refine h1.trans ?_
  have hL0 : 0 ≤ ℓ * L := hS.ellL_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hop hH, mul_le_mul_of_nonneg_right hexp hL0]

/-- **The displacement of the next iterate from the Euler curve:** for a row `r ≤ k + 1`,
`|Z^{[r+1]}_u − Z^E(u)| ≤ Λ_lf · Node · (u − s)` (`Z^{[r+1]} − Z^E = 𝒰 ζ^{[r]}`). -/
theorem retainedCmp_perturbation_succ_norm_le {r : ℕ} (hr : r ≤ k + 1) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖retainedCmpPerturbation prior hN s x (r + 1) u z‖ ≤
      retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * (u - s) := by
  rw [retainedCmpPerturbation_succ]
  exact norm_retainedCorrection_le_logFree hN hm (retainedCmpNodalField prior hN s x r z)
    (B := retainedTrajScaleNode (N + 1) b ℓ L) (fun i =>
      (pi_norm_le_iff_of_nonneg RetainedTrajectoryScale.node_nonneg).mpr fun j =>
        retainedCmp_nodeField_norm_le prior hm hS hc1 hcert hr i j) hu

/-- The Frobenius norm of the derivative of the next displacement: `|D_z(Z^{[r+1]}_u − Z^E(u))|_F ≤
Λ_lf (10/3) L_hull (u − s)` (`D_z(Z^{[r+1]} − Z^E) = 𝒰 D_zζ^{[r]}`). -/
theorem retainedCmp_perturbationDeriv_succ_frob_le {r : ℕ} (hr : r ≤ k + 1) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq (retainedCmpPerturbationDeriv prior hN s x (r + 1) u z)) ≤
      retainedOperatorConstantLogFree N h * ((10 / 3) * retainedTrajScaleHullCov ℓ L) * (u - s) := by
  rw [retainedCmpPerturbationDeriv_succ]
  exact retainedCmp_frob_correction_le hm (retainedCmpNodalFieldDeriv prior hN s x r z)
    (fun i j => retainedCmp_fieldDeriv_frob_le prior hm hS hc1 hcert hr i j) hu


omit hm hS hc1 hcert in
theorem retainedCmp_one_le_Dbar (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ) :
    1 ≤ retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ := by
  rw [RetainedTrajectoryScale.Dbar_eq]
  have h1 : 1 ≤ ℓ * d1 := one_le_mul_of_one_le_of_one_le hS.loss hS.intrinsic
  have h2 : 0 ≤ retainedTrajScaleQ (N + 1) b ℓ * (ℓ * L) :=
    mul_nonneg hS.Q_nonneg hS.ellL_pos.le
  nlinarith [sq_nonneg (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ)]

/-- The displacement `Z^{[r]}_u − Z^E(u)` at a node, `r ≤ k + 1`: for `r = 0` it vanishes. -/
theorem retainedCmp_perturbation_node_norm_le {r : ℕ} (hr : r ≤ k + 1) (i : Fin M)
    (j : Fin (N + 1)) :
    ‖retainedCmpPerturbation prior hN s x r (retainedNode hN x i j) z‖ ≤
      retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L *
        (retainedNode hN x i j - s) := by
  have hmem : retainedNode hN x i j ∈ Icc s (s + h) := retainedPicardNode_mem hN hm (i, j)
  cases r with
  | zero =>
    rw [retainedCmpPerturbation_zero, norm_zero]
    have := retainedOperatorConstantLogFree_nonneg N h
    have := RetainedTrajectoryScale.node_nonneg (J := N + 1) (b := b) (ℓ := ℓ) (L := L)
    have : 0 ≤ retainedNode hN x i j - s := by linarith [hmem.1]
    positivity
  | succ r' =>
    exact retainedCmp_perturbation_succ_norm_le prior hm hS hc1 hcert (by omega) hmem

/-- **The explicit bound of the trace data at the nodes** (`eq:trace-bound`): for every row
`r ≤ k + 1` and every node, `|T^{[r]}| ≤ Trace`, where `T^{[r]}` is the right side of
`eq:trace-identity` (`retainedCmpTraceData`).  The generic loss satisfies `16 C(2) + 1 ≤ ℓ`
(a fixed certificate constant: it absorbs the numerical constant of the Jeffreys bound). -/
theorem retainedCmp_traceData_le (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {r : ℕ}
    (hr : r ≤ k + 1) (i : Fin M) (j : Fin (N + 1)) :
    |retainedCmpTraceData prior hN s x r (retainedNode hN x i j) z| ≤
      retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ := by
  have hmem : retainedNode hN x i j ∈ Icc s (s + h) := retainedPicardNode_mem hN hm (i, j)
  have hτ : 0 < retainedNode hN x i j - s := by linarith [s_lt_retainedNode (hN := hN) hm i j]
  have hτh : retainedNode hN x i j - s ≤ h := by linarith [hmem.2]
  have hh := hS.step_pos
  have hτ1 : retainedNode hN x i j - s ≤ 1 := hτh.trans hS.h_le_one
  have hv2 : Real.exp (retainedNode hN x i j - s) ≤ 2 :=
    (Real.exp_le_exp.mpr hτh).trans hS.exp_h_le_two
  have hrow := retainedCmp_row prior hm hS hc1 hcert hr i j
  have hH : 0 ≤ retainedTrajScaleHullCov ℓ L := hS.hullCov_nonneg
  have hnode := retainedCmp_nodeField_norm_le prior hm hS hc1 hcert hr i j
  have hΔ := retainedCmp_perturbation_node_norm_le prior hm hS hc1 hcert hr i j
  have hΛ0 := retainedOperatorConstantLogFree_nonneg N h
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  -- the inner product term
  have hdz : |⟪retainedCmpPerturbation prior hN s x r (retainedNode hN x i j) z,
      retainedCmpField prior hN s x r (retainedNode hN x i j) z⟫| ≤
      retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L *
        (retainedNode hN x i j - s) * retainedTrajScaleNode (N + 1) b ℓ L :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hΔ hnode (norm_nonneg _)
      (mul_nonneg (mul_nonneg hΛ0 hNode0) hτ.le))
  -- the Jacobian trace term
  have hI : |Channel.operatorTrace ((Channel.posteriorCovariance prior (retainedNode hN x i j)
        (retainedCmpPicard prior hN s x r (retainedNode hN x i j) z)).comp
        (retainedCmpJacobian prior hN s x r (retainedNode hN x i j) z -
          ContinuousLinearMap.id ℝ _))| ≤
      retainedTrajScaleHullCov ℓ L * (2 * h * retainedTrajScaleHullCov ℓ L +
        retainedTrajScaleFrobDev (N + 1) h ℓ L) := by
    refine (abs_operatorTrace_comp_le_frobenius _ _).trans ?_
    refine mul_le_mul (retainedCmp_cov_frob prior hm hS hc1 hcert hr i j) ?_
      (Real.sqrt_nonneg _) hH
    set c := Real.exp (retainedNode hN x i j - s) - 1 with hc
    have hc0 : 0 ≤ c := by
      have := Real.one_le_exp (by linarith : (0:ℝ) ≤ retainedNode hN x i j - s)
      linarith
    have hc2 : c ≤ 2 * (retainedNode hN x i j - s) :=
      exp_sub_one_le_two_mul hτ.le hτ1
    have hid : retainedCmpJacobian prior hN s x r (retainedNode hN x i j) z -
        ContinuousLinearMap.id ℝ _ =
        (retainedCmpJacobian prior hN s x r (retainedNode hN x i j) z -
          (1 + c • Channel.posteriorCovariance prior s z)) -
        (-c) • Channel.posteriorCovariance prior s z := by
      ext v
      simp
      abel
    rw [hid]
    refine (sqrt_clmFrobeniusSq_sub_le _ _).trans ?_
    rw [sqrt_clmFrobeniusSq_smul, abs_neg, abs_of_nonneg hc0]
    have hF := retainedCmp_jacobian_frobDev prior hm hS hc1 hcert hr hmem
    have hs := retainedCmp_start_cov_frob prior hm hS hc1 hcert
    have hsL := retainedCmp_ellL_le_hullCov hS
    have : c * Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) ≤
        2 * h * retainedTrajScaleHullCov ℓ L := by
      have h1 := mul_le_mul hc2 (hs.trans hsL) (Real.sqrt_nonneg _) (by linarith)
      have h2 : 2 * (retainedNode hN x i j - s) * retainedTrajScaleHullCov ℓ L ≤
          2 * h * retainedTrajScaleHullCov ℓ L :=
        mul_le_mul_of_nonneg_right (by linarith) hH
      linarith
    linarith
  have hε := hS.epsilon_sq_guard
  have hcu := hrow.trace_row_le
  have := retainedCmp_traceTerms_le hτ hτh hv2 hτ1 hS.Q_nonneg (retainedCmp_one_le_Dbar hS) hh hℓ
    hε ENNReal.toReal_nonneg hrow.jeffreys (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hnode 2)
    hdz (retainedCmp_logFree_le_kop hS) hrow.trace_row_nonneg hcu hrow.trace_start_nonneg
    hrow.trace_start_le hI
  unfold retainedCmpTraceData retainedTrajScaleTrace
  exact this

end Nodal2

end SqrtDiffusion.RetainedComparison
