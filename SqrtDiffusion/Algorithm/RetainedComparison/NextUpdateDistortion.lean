import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateScaled

/-!
# Density distortion at the new nominal points of the next update (Track E2, part 4)

Source: `prop:approximate-exact-counterpart`(a) (snapshot 4398-4480), `lem:perturbed-euler-density`
(`eq:query-density`, constant `4`, `Posterior.outputDensity_le_perturbedEulerPoint`).

For the next update `k + 1` (and the candidate values `Z^{[k+2]}`), under `RetainedCmpCertified … k`
and the scale structure, each kind of new nominal point is a perturbation `Z^E(u) + Δ(z)` of the Euler
map with

* `|DΔ|_F² ≤ 1/4` (`retainedCmp_clmFrobeniusSq_le_quarter`, from `|DΔ|_F ≤ AuxJac ≤ 1/b³`), and
* the exponent of `eq:query-density` at most `9/16 = 1/16 + 1/2` (`retainedCmp_exponent_le`: the signed
  trace combination is at most `TraceDisp ≤ 1/16` and the four-term remainder at most `1/2`, guard
  `density_remainder_le`):
  - `retainedCmp_aux_distortion`: the auxiliary points `Δ = ±ω_{u₊} β_g` and the points of the equal-time
    test segments `Δ = ±θ ω_{u₊} β_g` (any real `a` with `|a| ≤ sinh(3h)`), `0 ≤ τ ≤ 3h`;
  - `retainedCmp_candidate_distortion`: the candidate values `Δ = Z^{[k+2]}_u − Z^E(u) = 𝒰 ζ^{[k+1]}(u)`,
    `τ = u − s`, `u ∈ [s, s+h]`.

The hypotheses are deterministic and pointwise in `z` (certificates `RetainedCmpCertified`); the
statements are the exact hypotheses `hD`, `hB` of `retainedCmp_auxMap_pushforward_le` /
`retainedCmp_perturbedEulerMap_pushforward_le`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Exponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s h : ℝ} {b d1 L ℓ Cs cρ : ℝ}

/-- **The distortion exponent of `eq:query-density` is at most `9/16` at every new nominal point.**
`Δ` is a perturbation of the Euler map with `‖Δ‖ ≤ δ`, `|DΔ|_F ≤ AuxJac`, signed trace combination
`r_s·Δ − tr DΔ ≤ 1/16`; at the starting point `tr C_s ≤ 80 Dbar` and `|C_s|_F ≤ ℓ L_h`
(consequences of the starting-point certificates); `0 ≤ τ ≤ 3h`. -/
theorem retainedCmp_exponent_le (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (z : EuclideanSpace ℝ ι) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ3 : τ ≤ 3 * h)
    {Δ : EuclideanSpace ℝ ι} {Δ' : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : ‖Δ‖ ≤ retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ)
    (hD : Real.sqrt (clmFrobeniusSq Δ') ≤ retainedTrajScaleAuxJac (N + 1) h ℓ L Cs cρ)
    (htr : ⟪z - Channel.posteriorMean prior s z, Δ⟫ - Channel.operatorTrace Δ' ≤ 1 / 16)
    (hCs : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L)
    (htrC : Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤
      80 * retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ) :
    ⟪z - Channel.posteriorMean prior s z, Δ⟫ - Channel.operatorTrace Δ' +
      4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
        τ ^ 2 * frobeniusSq (channelCovMat prior s z) + ‖Δ‖ ^ 2 + clmFrobeniusSq Δ') ≤
      9 / 16 := by
  have hdr := hS.density_remainder_le hτ0 hτ3
  have hΔ0 : 0 ≤ ‖Δ‖ := norm_nonneg _
  have hΔ2 : ‖Δ‖ ^ 2 ≤ retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ ^ 2 :=
    pow_le_pow_left₀ hΔ0 hΔ 2
  have hD0 := Real.sqrt_nonneg (clmFrobeniusSq Δ')
  have hD2 : clmFrobeniusSq Δ' ≤ retainedTrajScaleAuxJac (N + 1) h ℓ L Cs cρ ^ 2 := by
    have := pow_le_pow_left₀ hD0 hD 2
    rwa [Real.sq_sqrt (by unfold clmFrobeniusSq; exact frobeniusSq_nonneg _)] at this
  have hF0 : 0 ≤ frobeniusSq (channelCovarianceMatrix prior s z) := frobeniusSq_nonneg _
  have hF2 : frobeniusSq (channelCovMat prior s z) ≤ (ℓ * L) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCs 2
    rw [Real.sq_sqrt hF0] at this
    exact this
  have hT : Matrix.trace (channelCovMat prior s z) ≤
      80 * retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ := by
    rw [trace_channelCovMat]; exact htrC
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h1 : τ ^ 2 * Matrix.trace (channelCovMat prior s z) ≤
      τ ^ 2 * (80 * retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ) :=
    mul_le_mul_of_nonneg_left hT hτ2
  have h2 : τ ^ 2 * frobeniusSq (channelCovMat prior s z) ≤ τ ^ 2 * (ℓ * L) ^ 2 :=
    mul_le_mul_of_nonneg_left hF2 hτ2
  nlinarith

/-- The Frobenius smallness `|DΔ|_F² ≤ 1/4` from `|DΔ|_F ≤ AuxJac ≤ 1/b³`. -/
theorem retainedCmp_clmFrobeniusSq_le_quarter (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    {Δ' : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hD : Real.sqrt (clmFrobeniusSq Δ') ≤ retainedTrajScaleAuxJac (N + 1) h ℓ L Cs cρ) :
    clmFrobeniusSq Δ' ≤ 1 / 4 := by
  have h0 : (1 : ℝ) / 117964800 ≤ 1 / 2 := by norm_num
  have h1 : Real.sqrt (clmFrobeniusSq Δ') ≤ 1 / 2 :=
    hD.trans (hS.auxJac_le.trans (hS.inv_cube_le.trans h0))
  have h2 := (Real.sqrt_le_iff.1 h1).2
  linarith

end Exponent


section Distortion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s h : ℝ} {b d1 L ℓ Cs cρ : ℝ}
variable {hN : 0 < N} {x : Fin (M + 1) → ℝ}
variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z : EuclideanSpace ℝ ι} {k : ℕ}
  (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ)

include hm hS hc1 hcert

/-- The covariance trace at the starting point: `tr C_s(z) ≤ 80 Dbar`. -/
theorem retainedCmp_trace_start_le :
    Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤
      80 * retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ :=
  (retainedCmp_row prior hm hS hc1 hcert (r := 0) (Nat.zero_le _) ⟨0, hm.pos⟩ 0).trace_start_le

/-- **Distortion package at the auxiliary points and on the equal-time test segments**
(`prop:approximate-exact-counterpart`(a), auxiliary points).  For the next update `k + 1`, every
real `a` with `|a| ≤ ω_{u₊} = sinh(3h)` (`a = ±ω_{u₊}` at the auxiliary points, `a = ±θ ω_{u₊}`,
`0 ≤ θ ≤ 1`, on the segments) and `0 ≤ τ ≤ 3h`, the perturbation `Δ = a β_g` of the Euler map has

* `|DΔ|_F² ≤ 1/4`,
* the exponent of `eq:query-density` (`lem:perturbed-euler-density`, constant `4`)
  `r_s·Δ − tr DΔ + 4(τ² tr C_s + τ² |C_s|_F² + |Δ|² + |DΔ|_F²) ≤ 9/16`. -/
theorem retainedCmp_aux_distortion (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {a : ℝ} (ha : |a| ≤ Real.sinh (3 * h))
    (i : Fin M) (r : Fin (N + 1)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ3 : τ ≤ 3 * h) :
    clmFrobeniusSq (retainedCmpAuxPerturbationDeriv prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r
        z) ≤ 1 / 4 ∧
      ⟪z - Channel.posteriorMean prior s z,
          retainedCmpAuxPerturbation prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
        Channel.operatorTrace
          (retainedCmpAuxPerturbationDeriv prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z) +
        4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
          τ ^ 2 * frobeniusSq (channelCovMat prior s z) +
          ‖retainedCmpAuxPerturbation prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ^ 2 +
          clmFrobeniusSq
            (retainedCmpAuxPerturbationDeriv prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z)) ≤
        9 / 16 := by
  obtain ⟨hnorm, hfrob, htrace, -⟩ :=
    retainedCmp_scaledCoefficient_bounds prior hm hS hc1 hcert hp hℓ i r
  have hh := hS.step_pos
  have hsinh0 : 0 ≤ Real.sinh (3 * h) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsinh6 := retainedTrajScale_sinh_le hh.le hS.three_h_le_log_two
  have ha0 := abs_nonneg a
  have hΔ : ‖retainedCmpAuxPerturbation prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ≤
      retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := by
    unfold retainedCmpAuxPerturbation
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ha hnorm (norm_nonneg _) hsinh0).trans hS.sinh_coeff_le
  have hD : Real.sqrt (clmFrobeniusSq
      (retainedCmpAuxPerturbationDeriv prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z)) ≤
      retainedTrajScaleAuxJac (N + 1) h ℓ L Cs cρ := by
    unfold retainedCmpAuxPerturbationDeriv
    rw [sqrt_clmFrobeniusSq_smul]
    have hK0 : 0 ≤ 2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
        ((10 / 3) * retainedTrajScaleHullCov ℓ L) := by
      have := hS.S_ge; have := hS.J_pos; have := hS.Lam_bounds.1; have := hS.hullCov_nonneg
      positivity
    unfold retainedTrajScaleAuxJac
    calc |a| * Real.sqrt _ ≤ |a| * (2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) *
          retainedTrajScaleLam (N + 1) * ((10 / 3) * retainedTrajScaleHullCov ℓ L)) :=
          mul_le_mul_of_nonneg_left hfrob ha0
      _ ≤ 6 * h * _ := mul_le_mul_of_nonneg_right (ha.trans hsinh6) hK0
  have htr : ⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxPerturbation prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
      Channel.operatorTrace
        (retainedCmpAuxPerturbationDeriv prior hN s x a Cs (rhoJ cρ (N + 1)) (k + 1) i r z) ≤
      1 / 16 := by
    unfold retainedCmpAuxPerturbation retainedCmpAuxPerturbationDeriv
    rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub]
    have hT0 : 0 ≤ 2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
        retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ := by
      refine le_trans (abs_nonneg _) htrace
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    refine le_trans ?_ hS.traceDisp_le
    unfold retainedTrajScaleTraceDisp
    exact (mul_le_mul_of_nonneg_left htrace ha0).trans
      (mul_le_mul_of_nonneg_right (ha.trans hsinh6) hT0)
  refine ⟨retainedCmp_clmFrobeniusSq_le_quarter hS hD, ?_⟩
  exact retainedCmp_exponent_le prior hS z hτ0 hτ3 hΔ hD htr
    (hcert.start_cov prior hm) (retainedCmp_trace_start_le prior hm hS hc1 hcert)

/-- **Distortion package at the candidate values** (`prop:approximate-exact-counterpart`(a), candidate
values).  For every `u ∈ [s, s + h]`, the perturbation `Δ = Z^{[k+2]}_u − Z^E(u) = 𝒰ζ^{[k+1]}(u)` has
`|DΔ|_F² ≤ 1/4` and the exponent of `eq:query-density` at `τ = u − s` is at most `9/16`. -/
theorem retainedCmp_candidate_distortion (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    clmFrobeniusSq (retainedCmpPerturbationDeriv prior hN s x (k + 2) u z) ≤ 1 / 4 ∧
      ⟪z - Channel.posteriorMean prior s z, retainedCmpPerturbation prior hN s x (k + 2) u z⟫ -
        Channel.operatorTrace (retainedCmpPerturbationDeriv prior hN s x (k + 2) u z) +
        4 * ((u - s) ^ 2 * Matrix.trace (channelCovMat prior s z) +
          (u - s) ^ 2 * frobeniusSq (channelCovMat prior s z) +
          ‖retainedCmpPerturbation prior hN s x (k + 2) u z‖ ^ 2 +
          clmFrobeniusSq (retainedCmpPerturbationDeriv prior hN s x (k + 2) u z)) ≤ 9 / 16 := by
  have hh := hS.step_pos
  have hu0 : 0 ≤ u - s := by linarith [hu.1]
  have hu1 : u - s ≤ h := by linarith [hu.2]
  have hΛ := retainedCmp_logFree_le_kop hS (h := h)
  have hΛ0 := retainedOperatorConstantLogFree_nonneg N h
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  have hH := hS.hullCov_nonneg
  have hΔ : ‖retainedCmpPerturbation prior hN s x (k + 2) u z‖ ≤
      retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := by
    refine (retainedCmp_perturbation_succ_norm_le prior hm hS hc1 hcert (r := k + 1) le_rfl hu).trans ?_
    refine le_trans ?_ hS.cand_disp_le_delta
    calc retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * (u - s)
        ≤ retainedTrajScaleKop (N + 1) h * retainedTrajScaleNode (N + 1) b ℓ L * h :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΛ hNode0) hu1 hu0
            (mul_nonneg (RetainedTrajectoryScale.Kop_nonneg (J := N + 1) (h := h)) hNode0)
      _ = _ := by ring
  have hD : Real.sqrt (clmFrobeniusSq (retainedCmpPerturbationDeriv prior hN s x (k + 2) u z)) ≤
      retainedTrajScaleAuxJac (N + 1) h ℓ L Cs cρ := by
    refine (retainedCmp_perturbationDeriv_succ_frob_le prior hm hS hc1 hcert (r := k + 1) le_rfl
      hu).trans ?_
    refine le_trans ?_ hS.candJac_le_auxJac
    unfold retainedTrajScaleCandJac
    have hHH : 0 ≤ (10 / 3) * retainedTrajScaleHullCov ℓ L := by positivity
    calc retainedOperatorConstantLogFree N h * ((10 / 3) * retainedTrajScaleHullCov ℓ L) * (u - s)
        ≤ retainedTrajScaleKop (N + 1) h * ((10 / 3) * retainedTrajScaleHullCov ℓ L) * h :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΛ hHH) hu1 hu0 (mul_nonneg (RetainedTrajectoryScale.Kop_nonneg (J := N + 1) (h := h)) hHH)
      _ = _ := by ring
  have hTr0 : 0 ≤ retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ :=
    (abs_nonneg _).trans (retainedCmp_traceData_le prior hm hS hc1 hcert hℓ (r := k + 1) le_rfl
      ⟨0, hm.pos⟩ 0)
  have htr : ⟪z - Channel.posteriorMean prior s z, retainedCmpPerturbation prior hN s x (k + 2) u z⟫ -
      Channel.operatorTrace (retainedCmpPerturbationDeriv prior hN s x (k + 2) u z) ≤ 1 / 16 := by
    refine le_trans (le_abs_self _) ?_
    refine (abs_retainedCmp_signedTrace_perturbation_succ_le prior hN s x hm hp (k + 1) hu z
      (B := retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ) fun i j =>
        retainedCmp_traceData_le prior hm hS hc1 hcert hℓ le_rfl i j).trans ?_
    refine le_trans ?_ hS.traceDisp_le
    unfold retainedTrajScaleTraceDisp
    have hLam := hS.Lam_bounds
    have hSJ : 8 ≤ 12 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) := by
      have := hS.S_ge; have := hS.J_real; nlinarith
    have hlf : retainedOperatorConstantLogFree N h ≤ 8 * retainedTrajScaleLam (N + 1) := by
      unfold retainedOperatorConstantLogFree
      have he := hS.exp_h_le_two
      have : retainedTrajScaleLam (N + 1) = retainedLebesgue N := by
        simp [retainedTrajScaleLam]
      rw [this]
      have := retainedLebesgue_pos N
      nlinarith
    calc retainedOperatorConstantLogFree N h * retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ *
          (u - s)
        ≤ (8 * retainedTrajScaleLam (N + 1)) * retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ * h :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlf hTr0) hu1 hu0
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hS.Lam_bounds.1])) hTr0)
      _ ≤ 6 * h * (2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ) := by
        have hq : 0 ≤ h * (retainedTrajScaleLam (N + 1) * retainedTrajScaleTrace (N + 1) b d1 h L ℓ
            Cs cρ) := by
          have := hLam.1
          have : 0 ≤ retainedTrajScaleLam (N + 1) := by linarith
          positivity
        nlinarith [mul_le_mul_of_nonneg_right hSJ hq]
  refine ⟨retainedCmp_clmFrobeniusSq_le_quarter hS hD, ?_⟩
  exact retainedCmp_exponent_le prior hS z hu0 (by linarith) hΔ hD htr
    (hcert.start_cov prior hm) (retainedCmp_trace_start_le prior hm hS hc1 hcert)

end Distortion

end SqrtDiffusion.RetainedComparison
