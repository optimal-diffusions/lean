import SqrtDiffusion.Algorithm.RetainedComparison.InductionBase

/-!
# The retained exact-score comparison: the induction step (Track E1, part 2)

Source: the proof of `prop:approximate-exact-counterpart` (snapshot 4398-4480): "Suppose the posterior
certificates through `Z^{[k],⋆}` have been obtained ... When the new auxiliary tests accept,
`eq:starting-point-kl` and `eq:auxiliary-kl-remainder` transfer the starting point KL certificate to
their posteriors.  Together with their covariance and moment certificates, this closes the induction."

* `RetainedCmpPrefix … n`: the induction hypothesis, i.e. the Euler family and the families `0,…,n-1`
  (at every subinterval) are tested.  `RetainedCmpCertified … k` of the next-update package is
  `RetainedCmpPrefix … (k+1)` (`RetainedCmpPrefix.of_certified`, `RetainedCmpPrefix.toCertified`).
  The family `0` (nodal data of the Euler row `Z^{[0]} = Z^E`) is obtained from the prefix `n = 0`, which
  contains only the Euler family.
* `retainedCmp_prefix_row`: for `r ≤ n` the row facts of the iterate `Z^{[r]}` at every node (the real-time
  hull control of Track C), derived from the prefix.
* `retainedCmp_prefixCoefficient_norm_le`: `|β_g| ≤ Coeff` for the scaled Chebyshev coefficients of the
  next update (nodal data `ζ^{[n]}`), derived from these rows and the covariance at the starting point;
  `retainedCmp_aux_displacement_norm_le`: hence `|x^{aux} − Z^E(u₊)| ≤ ω_{u₊}|β_g| ≤ δ`.
* `retainedFamily_succ_of_certs` **(b)**: the next family `n` is tested, from the prefix, the Euler
  certificates and the certificates at its `2J` new auxiliary points (covariance, exponential moment,
  equal-time Jeffreys).  The coefficient bound, the displacement bound and the KL budget are derived;
  only the certificates at the new tested points are inputs.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### The induction hypothesis -/

section Prefix

variable (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι) (n : ℕ)
  (b d1 L ℓ : ℝ)

/-- **The induction hypothesis**: the Euler look-ahead family and the families `j < n` (nodal data
`ζ^{[j]}`, so that they certify the rows `Z^{[0]}, …, Z^{[n]}`) are tested at every subinterval. -/
structure RetainedCmpPrefix : Prop where
  euler : ∀ i : Fin M,
    RetainedCmpTested prior hN s h Cs cρ x i z (retainedCmpEulerField prior s z) 0 b d1 L ℓ
  family : ∀ j < n, ∀ i : Fin M,
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) j b d1 L ℓ

variable {hN s h Cs cρ x z n b d1 L ℓ}

theorem RetainedCmpPrefix.of_certified {k : ℕ}
    (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ) :
    RetainedCmpPrefix prior hN s h Cs cρ x z (k + 1) b d1 L ℓ :=
  ⟨hcert.euler, fun j hj i => hcert.family j (by omega) i⟩

theorem RetainedCmpPrefix.toCertified {k : ℕ}
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z (k + 1) b d1 L ℓ) :
    RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ :=
  ⟨hpre.euler, fun j hj i => hpre.family j (by omega) i⟩

theorem RetainedCmpPrefix.mono {m : ℕ} (hmn : m ≤ n)
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ) :
    RetainedCmpPrefix prior hN s h Cs cρ x z m b d1 L ℓ :=
  ⟨hpre.euler, fun j hj i => hpre.family j (by omega) i⟩

/-- Extending the prefix by the tested family `n`. -/
theorem RetainedCmpPrefix.succ
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ)
    (hn : ∀ i : Fin M,
      RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) n b d1 L ℓ) :
    RetainedCmpPrefix prior hN s h Cs cρ x z (n + 1) b d1 L ℓ :=
  ⟨hpre.euler, fun j hj i => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hpre.family j hj i
    · exact hn i⟩

end Prefix

/-! ### Rows, nodal data and coefficients derived from the prefix -/

section Derived

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ} {z : EuclideanSpace ℝ ι}
  {n : ℕ}

/-- **Row facts at a node, derived from the prefix** (as `retainedCmp_row`, for the rows `r ≤ n`). -/
theorem retainedCmp_prefix_row (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ) {r : ℕ} (hr : r ≤ n)
    (i : Fin M) (j : Fin (N + 1)) :
    RetainedCmpRowFacts prior s h (retainedNode hN x i j) z
      (retainedCmpPicard prior hN s x r (retainedNode hN x i j) z)
      (retainedTrajScaleHullCov ℓ L)
      (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ) := by
  cases r with
  | zero =>
    have := retainedCmp_rowFacts prior hm hS hc1 (hpre.euler i) (retainedNode_mem (hN := hN) hm i j)
    rw [retainedCmp_eulerField_iterate] at this
    exact this
  | succ r' =>
    exact retainedCmp_rowFacts prior hm hS hc1 (hpre.family r' (by omega) i)
      (retainedNode_mem (hN := hN) hm i j)

/-- **The mean offset at a node is at most `Node`** (`|ζ_{u_j}| ≲_log √(L_h/𝔏₂)`): the directional mean
offset bound of the row facts, with `|C_s|_op ≤ ℓ L_h` and `e^{2(u-s)} ≤ 4`. -/
theorem retainedCmp_node_norm_le_of_row
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hCs : ‖Channel.posteriorCovariance prior s z‖ ≤ ℓ * L) {u : ℝ} (hu1 : u - s ≤ h)
    {Z : EuclideanSpace ℝ ι}
    (hrow : RetainedCmpRowFacts prior s h u z Z (retainedTrajScaleHullCov ℓ L)
      (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ)) :
    ‖Channel.posteriorMean prior u Z - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤
      retainedTrajScaleNode (N + 1) b ℓ L := by
  set ζ := Channel.posteriorMean prior u Z - Real.exp (u - s) • Channel.posteriorMean prior s z
    with hζ
  have hmean := hrow.mean ζ
  have hexp2 : Real.exp (u - s) ^ 2 ≤ 4 := by
    have h1 : Real.exp (u - s) ≤ 2 := (Real.exp_le_exp.mpr hu1).trans hS.exp_h_le_two
    have h2 := Real.exp_pos (u - s)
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
    calc Real.exp (u - s) ^ 2 *
          ((64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) *
            ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫)
        ≤ 4 * ((64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) *
            ⟪Channel.posteriorCovariance prior s z ζ, ζ⟫) :=
          mul_le_mul_of_nonneg_right hexp2 (mul_nonneg hM0 hV)
      _ = _ := by ring
  have hsq := retainedCmp_sq_norm_le_of_directional ζ (Channel.posteriorCovariance prior s z)
    (by positivity) hmean'
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  have hsq' : ‖ζ‖ ^ 2 ≤ retainedTrajScaleNode (N + 1) b ℓ L ^ 2 := by
    rw [hS.node_sq]
    calc ‖ζ‖ ^ 2 ≤ (4 * (64 * interpolationRemainderConstant 2 *
        retainedTrajScaleQ (N + 1) b ℓ)) * ‖Channel.posteriorCovariance prior s z‖ := hsq
      _ ≤ (4 * (64 * interpolationRemainderConstant 2 *
        retainedTrajScaleQ (N + 1) b ℓ)) * (ℓ * L) :=
          mul_le_mul_of_nonneg_left hCs (by positivity)
      _ = _ := by ring
  nlinarith [norm_nonneg ζ]

/-- The covariance at the starting point as an operator norm, from the Frobenius certificate. -/
theorem retainedCmp_start_cov_op_of_frob
    (hcs : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L) :
    ‖Channel.posteriorCovariance prior s z‖ ≤ ℓ * L := by
  refine (norm_le_sqrt_clmFrobeniusSq _).trans ?_
  rw [clmFrobeniusSq_posteriorCovariance]
  exact hcs

/-- **`eq:scaled-coefficient-bounds`, first bound, from the prefix**: every scaled Chebyshev coefficient of
the update with nodal data `ζ^{[n]}` satisfies `|β_g| ≤ Coeff = 2 C_* e^{c_ρ} J Λ Node`.  It uses the rows
`r ≤ n` certified by the prefix and the covariance bound at the starting point; no certificate of the new
update enters. -/
theorem retainedCmp_prefixCoefficient_norm_le (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ)
    (hcs : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L)
    (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) n i r z‖ ≤
      retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ := by
  have hC := hS.aux_scale
  have hCs := retainedCmp_start_cov_op_of_frob prior hcs
  have h1 := norm_retainedCmpAuxCoefficient_rhoJ_le prior hN s x hm Cs cρ n i r z
    (by linarith) hS.rho_nonneg
    (B := retainedTrajScaleNode (N + 1) b ℓ L) (fun k' _ j => by
      have hmem := retainedNode_mem (hN := hN) hm k' j
      have hu1 : retainedNode hN x k' j - s ≤ h := by
        have := (retainedTraj_time_bounds hm hmem).2
        linarith
      exact retainedCmp_node_norm_le_of_row prior hS hCs hu1
        (retainedCmp_prefix_row prior hm hS hc1 hpre le_rfl k' j))
  refine h1.trans ?_
  unfold retainedTrajScaleCoeff
  exact mul_le_mul_of_nonneg_right (retainedCmp_eight_le_two_lam hS)
    RetainedTrajectoryScale.node_nonneg

end Derived

/-! ### Displacement of the auxiliary points -/

section Displacement

variable {hN : 0 < N} {s : ℝ} {x : Fin (M + 1) → ℝ}

theorem retainedCmp_abs_hullAuxSign (σ : Bool) : |hullAuxSign σ| = 1 := by
  cases σ <;> simp [hullAuxSign]

/-- **The displacement of an auxiliary point is `±ω_{u₊}β_g`**:
`x^{aux}_{ι,r,±} − Z^E(u₊) = ± sinh(3h) · 𝒱_{ι,r}^{(ρ)} f`, for the nodal data `f` of the iterate `Z^{[j]}`
with field `F`. -/
theorem retainedCmp_aux_displacement_eq (h Cs ρ : ℝ) (i : Fin M) (z : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (j : ℕ) (q : Fin (N + 1) × Bool) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (retainedTrajAux prior hN s h Cs ρ x i z F j q) =
      (hullAuxSign q.2 * Real.sinh (3 * h)) •
        retainedScaledCoefficient hN s x
          (retainedNodalData hN s x (Channel.posteriorMean prior s z) F
            (retainedPicard hN s x z (Channel.posteriorMean prior s z) F j)) Cs ρ i q.1 := by
  refine (retainedHullAuxPoint_displacement prior s h Cs ρ z
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z j i) q).trans ?_
  unfold retainedHullAuxDisplacement retainedScaledCoefficient retainedHullCoefficients
  rw [smul_smul]
  congr 1
  ring

/-- `|x^{aux} − Z^E(u₊)| ≤ sinh(3h) |β_g| ≤ δ` from the coefficient bound. -/
theorem retainedCmp_aux_displacement_norm_le {b d1 h L ℓ Cs cρ : ℝ}
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ) (i : Fin M) (z : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (j : ℕ) (q : Fin (N + 1) × Bool)
    (hβ : ‖retainedScaledCoefficient hN s x
      (retainedNodalData hN s x (Channel.posteriorMean prior s z) F
        (retainedPicard hN s x z (Channel.posteriorMean prior s z) F j)) Cs (rhoJ cρ (N + 1)) i
        q.1‖ ≤ retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ) :
    ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z F j q)‖ ≤
      retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := by
  rw [retainedCmp_aux_displacement_eq, norm_smul, Real.norm_eq_abs, abs_mul,
    retainedCmp_abs_hullAuxSign, one_mul,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hS.step_pos]))]
  exact (mul_le_mul_of_nonneg_left hβ (Real.sinh_nonneg_iff.mpr (by linarith [hS.step_pos]))).trans
    hS.sinh_coeff_le

end Displacement

/-! ### (b) The induction step -/

section Step

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ} {z : EuclideanSpace ℝ ι}
  {n : ℕ}

/-- **(b) The induction step** (`retainedFamily_succ_of_certs`).  Suppose the Euler family and the families
`j < n` are tested (`RetainedCmpPrefix … n`, rows `Z^{[0]}, …, Z^{[n]}` certified), the Euler certificates
hold, and the certificates of `RetainedCmpPointCert` hold at the `2J` new auxiliary points of the update `n`
(nodal data `ζ^{[n]}`; "when the new auxiliary tests accept").  Then the family `n` is tested: constants
`(ℓ L_h, ℓ 𝔡₁, Q, δ)`, covariance and exponential moment at the new points (the certificates), the
displacement `|x^{aux} − Z^E(u₊)| ≤ δ` (derived from the coefficient bound of the prefix) and the KL budget
`Σ_q KL(ν_{s,z} ‖ ν_{u₊,x^{aux}_q}) ≤ Q` (derived by the exponential family identity
`eq:starting-point-kl`, with the cross term bounded by the displacement and the mean displacement at the
Euler look-ahead point).  Nothing about the new iterate `Z^{[n+1]}` is assumed. -/
theorem retainedFamily_succ_of_certs (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hpre : RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ)
    (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z) (i : Fin M)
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
  refine retainedCmp_point_kl_le prior hS hE (hpts q).equal_time ?_
  have := hdisp q
  rwa [retainedCmp_disp_eq] at this

/-- (b) in terms of the certificates of the next-update package: from `RetainedCmpCertified … k` (rows
`≤ k + 1`) to the family `k + 1`. -/
theorem retainedFamily_succ_of_certified (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {k : ℕ}
    (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ)
    (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z) (i : Fin M)
    (hpts : ∀ q : Fin (N + 1) × Bool, RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior)
        (k + 1) q)) :
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) (k + 1) b d1 L ℓ :=
  retainedFamily_succ_of_certs prior hm hS hc1 (RetainedCmpPrefix.of_certified prior hcert) hE i hpts

end Step

end SqrtDiffusion.RetainedComparison
