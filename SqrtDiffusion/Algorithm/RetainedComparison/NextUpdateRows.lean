import SqrtDiffusion.Posterior.RetainedTrajectory.RhoJ
import SqrtDiffusion.Posterior.RetainedTrajectory.TraceData
import SqrtDiffusion.Parameters.RetainedTrajectorySchedule
import SqrtDiffusion.Probability.HellingerDensityL2

/-!
# Row certificates for the next update of the retained exact-score comparison (Track E2, part 1)

Source: `prop:approximate-exact-counterpart` (snapshot 4398-4480) and its use of
`lem:trajectory-neighborhood` (snapshot 3235).  This module turns the **posterior certificates** of the
tested families into explicit **pointwise** facts about the retained exact-score iterates
`Z^{[r]}_u(z)`, `u` a node of the mesh.  Everything is deterministic in the starting point `z`: the
certificates are hypotheses (`RetainedCmpCertified`), there is no execution record and no good-prefix
event, and no complex ellipse covariance.

* `retainedCmpEulerField`: the field `F(t,y) = e^{t-s} m_s(z)` whose first update is the Euler curve
  (its nodal data vanish).  The family `RetainedTrajectoryTested … retainedCmpEulerField … 0` is the
  Euler look-ahead family (all `2J` auxiliary points equal `Z^E(u_+)`).
* `RetainedCmpTested`: the tested constants `(ℓ L_h, ℓ 𝔡₁, Q, δ)` of `RetainedTrajectoryScale`.
* `RetainedCmpCertified … k`: the Euler family and the families `0..k` (the certificates of the
  iterates `Z^{[0]}, …, Z^{[k+1]}`), at every subinterval.
* `RetainedCmpRowFacts`: covariance, directional mean offset, Hellinger, Jeffreys and covariance
  traces of one row, at one time.
* `retainedCmp_rowFacts`, `retainedCmp_row`: these facts from the certificates, through the real-time
  hull control of Track C (`retainedTraj_*`).
-/

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Euler
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-- The constant-in-the-point field `F(t, y) = e^{t-s} m_s(z)`; its centered nodal data vanish, so the
first update of the retained Picard iteration with this field is the Euler curve. -/
def retainedCmpEulerField (z : EuclideanSpace ℝ ι) : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun t _ => retainedCachedMean s (Channel.posteriorMean prior s z) t

theorem retainedCmp_nodalData_eulerField (z : EuclideanSpace ℝ ι) (Y : ℝ → EuclideanSpace ℝ ι) :
    retainedNodalData hN s x (Channel.posteriorMean prior s z) (retainedCmpEulerField prior s z) Y =
      fun _ _ => 0 := by
  funext i j
  simp [retainedNodalData, retainedCmpEulerField]

theorem retainedCmp_correction_zero (u : ℝ) :
    retainedCorrection hN s x (fun (_ : Fin M) (_ : Fin (N + 1)) => (0 : EuclideanSpace ℝ ι)) u = 0 := by
  rw [retainedCorrection_eq_linForm]
  simp [retainedCmpLinForm]

/-- The first update with the field `retainedCmpEulerField` is the Euler map. -/
theorem retainedCmp_eulerField_iterate (z : EuclideanSpace ℝ ι) (u : ℝ) :
    retainedTrajIterate prior hN s x z (retainedCmpEulerField prior s z) 0 u =
      eulerMap prior s (u - s) z := by
  unfold retainedTrajIterate
  rw [retainedPicard_succ, retainedCmp_nodalData_eulerField, retainedCmp_correction_zero, add_zero]
  simp [directEulerCurve, eulerMap]

/-- **The auxiliary points of the Euler look-ahead family all equal `Z^E(u₊)`**: the nodal data of the
field `retainedCmpEulerField` vanish, hence so do the Chebyshev coefficients. -/
theorem retainedCmp_eulerField_auxPoint (h Cs ρ : ℝ) (i : Fin M) (z : EuclideanSpace ℝ ι)
    (b : Fin (N + 1) × Bool) :
    retainedTrajAux prior hN s h Cs ρ x i z (retainedCmpEulerField prior s z) 0 b =
      z + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z := by
  unfold retainedTrajAux retainedHullAuxPoint retainedHullAuxDisplacement retainedHullCoefficients
  have h0 : retainedCoefficient hN s x
      (retainedNodalData hN s x (Channel.posteriorMean prior s z) (retainedCmpEulerField prior s z)
        (retainedPicard hN s x z (Channel.posteriorMean prior s z) (retainedCmpEulerField prior s z) 0))
      i b.1 = 0 := by
    rw [retainedCmp_nodalData_eulerField, retainedCoefficient_eq_sum]
    simp
  simp [h0]

end Euler

structure RetainedCmpRowFacts (s h u : ℝ) (z Z : EuclideanSpace ℝ ι)
    (Lcov Mrem Q Dbar : ℝ) : Prop where
  cov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u Z)) ≤ Lcov
  mean : ∀ v : EuclideanSpace ℝ ι,
    ⟪v, Channel.posteriorMean prior u Z - Real.exp (u - s) • Channel.posteriorMean prior s z⟫ ^ 2 ≤
      Real.exp (u - s) ^ 2 * (Mrem * ⟪Channel.posteriorCovariance prior s z v, v⟫)
  hellinger : squaredHellinger (Channel.posterior prior s z) (Channel.posterior prior u Z) ≤ Mrem
  jeffreys_ne_top : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u Z) ≠ ∞
  jeffreys : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u Z)).toReal ≤
    (2 / 3) * ((u - s) / h) * Q + 1792 * (17 * (u - s) * h * Dbar / (1 / 80)) ^ 2
  trace_start_nonneg : 0 ≤ Channel.operatorTrace (Channel.posteriorCovariance prior s z)
  trace_start_le : Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤ 80 * Dbar
  trace_row_nonneg : 0 ≤ Channel.operatorTrace (Channel.posteriorCovariance prior u Z)
  trace_row_le : Channel.operatorTrace (Channel.posteriorCovariance prior u Z) ≤
    Real.exp (u - s) ^ 2 * (160 * (Dbar + Real.log 4))

abbrev RetainedCmpTested (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (j : ℕ)
    (b d1 L ℓ : ℝ) : Prop :=
  RetainedTrajectoryTested prior hN s h Cs (rhoJ cρ (N + 1)) x i z F j (ℓ * L) (ℓ * d1)
    (retainedTrajScaleQ (N + 1) b ℓ) (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ)

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ}

theorem retainedCmp_rowFacts (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {i : Fin M} {z : EuclideanSpace ℝ ι}
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {j : ℕ}
    (hT : RetainedCmpTested prior hN s h Cs cρ x i z F j b d1 L ℓ)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    RetainedCmpRowFacts prior s h u z (retainedTrajIterate prior hN s x z F j u)
      (retainedTrajScaleHullCov ℓ L)
      (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ) := by
  obtain ⟨hρ0, hρ0'⟩ := rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hS.rho_nonneg hc1
  have hρ : 1 ≤ rhoJ cρ (N + 1) := hρ0
  have hρ' : rhoJ cρ (N + 1) ≤ 21 / 20 := hρ0'
  have hh := hS.step_pos
  have h3 := hS.three_h_le_log_two
  have hC := hS.aux_scale
  have hDb : 0 ≤ retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ := hS.Dbar_nonneg
  have hlog := retainedTraj_log_nonneg (L := ℓ * L) hS.ellL_pos
  have hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget (ℓ * L) (ℓ * d1)
      (retainedTrajScaleQ (N + 1) b ℓ) (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ) +
      Real.log (16 / ((1 / 80) * min 1 (ℓ * L)))) ≤ 1 / 80 := by
    refine le_trans ?_ hS.tilt_guard
    have h0 : 0 ≤ positiveTrajectoryBudget (ℓ * L) (ℓ * d1)
      (retainedTrajScaleQ (N + 1) b ℓ) (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ) +
      Real.log (16 / ((1 / 80) * min 1 (ℓ * L))) := add_nonneg hDb hlog
    have := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg h] :
      64 * (17 * h ^ 2) ≤ 64 * (18 * h ^ 2)) h0
    exact this
  have hctrl := retainedTraj_hullControl prior hm hh h3 hρ hρ' hC hT hc hu
  obtain ⟨hcoef, -, hsum, hςnn, hς3, -⟩ :=
    retainedTraj_coefficients (N := N) (Cstar := Cs) (ρ := rhoJ cρ (N + 1)) hm hh h3 hρ hρ' hC hu
  obtain ⟨hKL0, hKLQ⟩ := retainedTraj_klSum_le prior hT
  have htime := retainedTraj_time_bounds hm hu
  have hu1 : u - s ≤ h := by linarith [htime.2]
  have hcn : ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 18 * h ^ 2 := by
    have := hcoef.c_le
    have h0 : 0 ≤ u - s := by linarith [htime.1]
    nlinarith [mul_le_mul_of_nonneg_right hu1 hh.le]
  have hcn0 : 0 ≤ ‖Predictor.hullEulerOffset s h (u : ℂ)‖ := norm_nonneg _
  have hrem := hS.remainder_le hcn0 hcn (S := ∑ b : Fin (N + 1) × Bool,
      (retainedHullWeightsAt N s h Cs (rhoJ cρ (N + 1)) (x i.castSucc) (x i.succ) (u : ℂ) b).re)
    (by rw [hsum]; linarith) hKL0 hKLQ
  have hrem' : retainedTrajRemainder
      (∑ b : Fin (N + 1) × Bool,
        (retainedHullWeightsAt N s h Cs (rhoJ cρ (N + 1)) (x i.castSucc) (x i.succ) (u : ℂ) b).re)
      ‖Predictor.hullEulerOffset s h (u : ℂ)‖
      (positiveTrajectoryBudget (ℓ * L) (ℓ * d1) (retainedTrajScaleQ (N + 1) b ℓ)
        (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ))
      (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z F j b))).toReal) ≤
      64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ := hrem
  obtain ⟨hpost, -, ⟨hL2, hL2int⟩, -, -, -⟩ := hctrl
  have hmeasd := measurable_retainedTrajDensity prior hm hh (by linarith : 0 < Cs)
    (by linarith : (0:ℝ) < rhoJ cρ (N + 1)) hu (hN := hN) (z := z) (F := F) (k := j)
  have hnnd := retainedTraj_density_nonneg prior hm hh (by linarith : 0 < Cs)
    (by linarith : (0:ℝ) < rhoJ cρ (N + 1)) hu (hN := hN) (z := z) (F := F) (k := j)
  have hC20 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hQ0 := hS.Q_nonneg
  have hMrem0 : 0 ≤ 64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ := by
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact retainedTraj_covariance prior hm hh h3 hρ hρ' hC hT hc hu
  · intro v
    refine (retainedTraj_mean_offset prior hm hh h3 hρ hρ' hC hT hc hu v).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right hrem' ?_
    exact Channel.posteriorCovariance_nonneg prior s z v
  · have hpost' : Channel.posterior prior u (retainedTrajIterate prior hN s x z F j u) =
        (Channel.posterior prior s z).withDensity (fun y => ENNReal.ofReal
          (retainedTrajDensity prior hN s h Cs (rhoJ cρ (N + 1)) x i z F j u y)) := hpost
    exact (squaredHellinger_le_integral_density_sub_one_sq _ _ _ hmeasd hnnd hpost' hL2).trans
      (hL2int.trans hrem')
  · exact (retainedTraj_jeffreys_le_time prior hm hh h3 hρ hρ' hC hT hc hu).1
  · have hb := (retainedTraj_jeffreys_le_time prior hm hh h3 hρ hρ' hC hT hc hu).2
    refine ENNReal.toReal_le_of_le_ofReal ?_ hb
    have h0 : 0 ≤ u - s := by linarith [htime.1]
    positivity
  · exact (retainedTraj_covariance_traces prior hm hh h3 hρ hρ' hC hT hc hu).1.1
  · exact (retainedTraj_covariance_traces prior hm hh h3 hρ hρ' hC hT hc hu).1.2
  · exact (retainedTraj_covariance_traces prior hm hh h3 hρ hρ' hC hT hc hu).2.1
  · exact (retainedTraj_covariance_traces prior hm hh h3 hρ hρ' hC hT hc hu).2.2


section Certified

/-- **The certificates at a starting point `z` through the family `k`.**  The Euler look-ahead family
(first update with the field `retainedCmpEulerField`) and the families `j ≤ k` of the auxiliary points
of the updates `0, …, k` (cache and field `m_s(z)`, `m`), at every subinterval; the tested constants are
`(ℓ L_h, ℓ 𝔡₁, Q, δ)` of `RetainedTrajectoryScale`.  They certify the rows `Z^{[0]}, …, Z^{[k+1]}`. -/
structure RetainedCmpCertified (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ)
    (z : EuclideanSpace ℝ ι) (k : ℕ) (b d1 L ℓ : ℝ) : Prop where
  euler : ∀ i : Fin M,
    RetainedCmpTested prior hN s h Cs cρ x i z (retainedCmpEulerField prior s z) 0 b d1 L ℓ
  family : ∀ j ≤ k, ∀ i : Fin M,
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) j b d1 L ℓ

/-- **The good set `{z | RetainedCmpCertified … z k …}`**: the starting points at which the certificates
through the family `k` hold.  It is an arbitrary subset of `ℝ^d`; no measurability is assumed (the
domination statements restrict to measurable `S ⊆ Good`). -/
def retainedCmpGood (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ) (k : ℕ)
    (b d1 L ℓ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ}

/-- The covariance at the starting point: `|C_s(z)|_F ≤ ℓ L_h`. -/
theorem RetainedCmpCertified.start_cov {z : EuclideanSpace ℝ ι} {k : ℕ}
    (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ) (hm : RetainedMeshHyp s h x) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L :=
  (hcert.euler ⟨0, hm.pos⟩).cov_start

/-- **Row facts at a node.**  For `r ≤ k + 1` the iterate `Z^{[r]}` at the node `u_{ι,j}`: the Euler row
(`r = 0`) comes from the Euler look-ahead family and the row `r = j' + 1` from the family `j'`. -/
theorem retainedCmp_row (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z : EuclideanSpace ℝ ι} {k : ℕ}
    (hcert : RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ) {r : ℕ} (hr : r ≤ k + 1)
    (i : Fin M) (j : Fin (N + 1)) :
    RetainedCmpRowFacts prior s h (retainedNode hN x i j) z
      (retainedCmpPicard prior hN s x r (retainedNode hN x i j) z)
      (retainedTrajScaleHullCov ℓ L)
      (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleQ (N + 1) b ℓ)
      (retainedTrajScaleDbar (N + 1) b d1 h L ℓ Cs cρ) := by
  cases r with
  | zero =>
    have := retainedCmp_rowFacts prior hm hS hc1 (hcert.euler i) (retainedNode_mem (hN := hN) hm i j)
    rw [retainedCmp_eulerField_iterate] at this
    exact this
  | succ r' =>
    exact retainedCmp_rowFacts prior hm hS hc1 (hcert.family r' (by omega) i) (retainedNode_mem (hN := hN) hm i j)

end Certified

end SqrtDiffusion.RetainedComparison
