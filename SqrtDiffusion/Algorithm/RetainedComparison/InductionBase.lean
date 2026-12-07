import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateScaled
import SqrtDiffusion.Tests.PosteriorCertificatePropagation

/-!
# The retained exact-score comparison: certificates, tested-family assembly and the Euler base (Track E1, part 1)

Source: `prop:approximate-exact-counterpart` (snapshot 4398-4480: "At the starting point ... Acceptance
of the mixed-time test gives the starting point KL certificate at the look-ahead point ... When the new
auxiliary tests accept, `eq:starting-point-kl` and `eq:auxiliary-kl-remainder` transfer the starting
point KL certificate to their posteriors"), `eq:starting-point-kl` (snapshot 7556), `eq:auxiliary-kl-remainder`
(7568) and the KL chain rule of `prop:two-test-certificates` (4208-4250).

Everything is **deterministic in the starting point `z`**; certificates at the tested points are explicit
hypotheses (no execution record, no complex ellipse covariance).  This module defines

* `RetainedCmpEulerCert`: the certificates at the starting point `(s,z)` and at the Euler look-ahead
  point `Z^E(u₊) = eulerMap prior s (3h) z`: covariance, exponential moment `eq:exp-moment` (`1/32`, `ℓ𝔡₁`),
  the mean displacement bound `|ζ_E|² ≤ ℓ L_h` and the mixed-time Jeffreys bound
  `J(ν_{s,z}, ν_{u₊,Z^E(u₊)}) ≤ ℓ/(2𝔏₂)`;
* `RetainedCmpPointCert`: the certificates at one new tested point `y` (an auxiliary point): covariance
  `|C_{u₊}(y)|_F ≤ ℓ L_h`, exponential moment, and the equal-time Jeffreys bound
  `J(ν_{u₊,Z^E(u₊)}, ν_{u₊,y}) ≤ ℓ/(4𝔏₂)`; `retainedCmpPointCert_of_mean` derives the equal-time bound
  from the mean displacement bound at `y` (the route of `eq:derived-equal-time-certificate`);
* `RetainedCmpPrefix`: the tested families `0,…,n-1` (and the Euler family) at every subinterval, as
  `RetainedCmpTested`; it is the induction hypothesis (`RetainedCmpCertified … k` is `RetainedCmpPrefix … (k+1)`);
* `retainedCmp_cross_guard`: `δ √(ℓ L_h) ≤ ℓ/(32 𝔏₂)` from the scale structure (the cross term of
  `eq:auxiliary-kl-remainder`, `|v₁Δ·ζ_E| ≤ 2δ|ζ_E|`);
* `retainedCmp_point_kl_le`: the KL chain `eq:starting-point-kl` and its remainder bound:
  `KL(ν_{s,z} ‖ ν_{u₊,y}) ≤ ℓ/𝔏₂` from the Euler certificates, the equal-time certificate at `y` and
  `|y − Z^E(u₊)| ≤ δ`;
* `retainedCmp_tested_of_points`: the assembly of `PositiveTrajectoryTested` (constants
  `(ℓ L_h, ℓ 𝔡₁, Q, δ)`) from the pointwise facts, the KL budget `Q = 2Jℓ/𝔏₂` being the sum of `2J`
  per-point bounds `ℓ/𝔏₂` (`retainedTrajScale_kl_sum_le`);
* `retainedFamily_zero` **(a)**: the Euler look-ahead family `RetainedCmpTested … retainedCmpEulerField … 0`,
  including the KL budget for the `2J` points all equal to `Z^E(u₊)`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

/-! ### The cross term guard -/

section Guard

variable {J : ℕ} {b d1 h L ℓ Cs cρ : ℝ}

/-- **The cross term of `eq:auxiliary-kl-remainder` is small**: `δ √(ℓ L_h) ≤ ℓ/(32 𝔏₂)`.  Here
`δ = 12 C_* e^{c_ρ} h J Λ Node`, `Node² = 512 C(2) J ℓ² L_h/𝔏₂`; the proof compares
`δ² ℓ L_h ≤ 663552 (C(2) S² ℓ² J⁵) ℓ (hL_h)²/𝔏₂` with the budget `10¹² C(2) S² ℓ² J⁵ ≤ 𝔏₂`,
`10¹² ℓ ≤ 𝔏₂` and `h L_h ≤ 𝔏₂⁻⁴`. -/
theorem retainedCmp_cross_guard (hS : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ) :
    retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L) ≤ ℓ / (32 * b) := by
  set S := Cs * Real.exp cρ with hSdef
  set C2 := interpolationRemainderConstant 2 with hC2def
  have hb := hS.b_pos
  have hb1 := hS.one_le_b
  have hℓ := hS.loss
  have hL0 := hS.L_pos
  have hh0 := hS.step_pos
  have hℓL0 : 0 ≤ ℓ * L := hS.ellL_pos.le
  have hδ0 := hS.delta_nonneg
  have hC : 1 ≤ C2 := one_le_interpolationRemainderConstant_two
  have hS4 : 4 ≤ S := hS.S_ge
  have hJ := hS.J_real
  have hΛ := hS.Lam_sq_le
  have hX : 1000000000000 * (C2 ^ 1 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 5) ≤ b :=
    hS.mono_le 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hℓb := hS.loss_le
  have hhL := hS.product
  have hhL0 : 0 ≤ h * L := by positivity
  set P := C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 5 with hP
  have hP0 : 0 ≤ P := by positivity
  have hPb : P ≤ b / 1000000000000 := by
    rw [le_div_iff₀ (by norm_num)]
    have : C2 ^ 1 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 5 = P := by rw [hP]; ring
    rw [this] at hX
    linarith
  have hℓb' : ℓ ≤ b / 1000000000000 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hnode := hS.node_sq_eq
  have hδsq : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 =
      144 * S ^ 2 * h ^ 2 * (J : ℝ) ^ 2 * retainedTrajScaleLam J ^ 2 *
        (512 * C2 * (J : ℝ) * ℓ ^ 2 * L / b) := by
    rw [RetainedTrajectoryScale.delta_eq]
    calc (12 * S * h * (J : ℝ) * retainedTrajScaleLam J * retainedTrajScaleNode J b ℓ L) ^ 2
        = (12 * S * h * (J : ℝ) * retainedTrajScaleLam J) ^ 2 *
          retainedTrajScaleNode J b ℓ L ^ 2 := by ring
      _ = _ := by rw [hnode]; ring
  have hexp : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 * (ℓ * L) =
      (73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 3) * ℓ * retainedTrajScaleLam J ^ 2 *
        (h * L) ^ 2) / b := by
    rw [hδsq]; ring
  have hstep : (73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 3) * ℓ * retainedTrajScaleLam J ^ 2 *
        (h * L) ^ 2) / b ≤
      (73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 3) * ℓ * (9 * (J : ℝ) ^ 2) *
        (1 / b ^ 4) ^ 2) / b := by
    have hnn : 0 ≤ 73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 3) * ℓ := by positivity
    have h1 : (h * L) ^ 2 ≤ (1 / b ^ 4) ^ 2 := pow_le_pow_left₀ hhL0 hhL 2
    have h2 : 0 ≤ retainedTrajScaleLam J ^ 2 := sq_nonneg _
    gcongr
  have hform : (73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J : ℝ) ^ 3) * ℓ * (9 * (J : ℝ) ^ 2) *
        (1 / b ^ 4) ^ 2) / b = 663552 * P * ℓ / b ^ 9 := by
    rw [hP]; field_simp; ring
  have hPl : P * ℓ ≤ b ^ 2 / 1000000000000000000000000 := by
    have := mul_le_mul hPb hℓb' (by linarith) (by positivity)
    nlinarith
  have hb9 : b ^ 4 ≤ b ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
  have hfin : 663552 * P * ℓ / b ^ 9 ≤ 1 / (1024 * b ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : b ^ 2 * b ^ 2 = b ^ 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hPl (by positivity : (0 : ℝ) ≤ 663552 * 1024 * b ^ 2),
      pow_pos hb 4]
  have hℓ2 : 1 / (1024 * b ^ 2) ≤ (ℓ / (32 * b)) ^ 2 := by
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg b)]
  have hsq : (retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L)) ^ 2 ≤
      (ℓ / (32 * b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hℓL0, hexp]
    exact hstep.trans (hform.le.trans (hfin.trans hℓ2))
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

end Guard

/-! ### Certificates -/

section Certificates

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h b d1 L ℓ : ℝ)

/-- **Certificates at the starting point and at the Euler look-ahead point** `Z^E(u₊)`, `u₊ = s + 3h`
(`prop:approximate-exact-counterpart`: "Require the covariance, mean displacement, mixed-time Jeffreys,
and equal-time Jeffreys certificates with fixed constants"; here the constants are explicit multiples of
the generic loss `ℓ`).

* `cov_start`, `exp_start`: `|C_s(z)|_F ≤ ℓ L_h` and the exponential moment bound `eq:exp-moment`
  (exponent `1/32`, constant `ℓ 𝔡₁`) at the starting point;
* `cov_euler`, `exp_euler`: the same at `Z^E(u₊)`;
* `mean_euler`: the mean displacement at the Euler look-ahead point,
  `|e^{-3h} m_{u₊}(Z^E(u₊)) − m_s(z)|² ≤ ℓ L_h`;
* `mixed`: the mixed-time Jeffreys certificate `J(ν_{s,z}, ν_{u₊,Z^E(u₊)}) ≤ ℓ/(2𝔏₂)`. -/
structure RetainedCmpEulerCert (z : EuclideanSpace ℝ ι) : Prop where
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L
  exp_start : PosteriorExpMoment prior s z (1 / 32) (ℓ * d1)
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
    (eulerMap prior s (3 * h) z))) ≤ ℓ * L
  exp_euler : PosteriorExpMoment prior (s + 3 * h) (eulerMap prior s (3 * h) z) (1 / 32) (ℓ * d1)
  mean_euler : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h)
    (eulerMap prior s (3 * h) z) - Channel.posteriorMean prior s z‖ ^ 2 ≤ ℓ * L
  mixed : jeffreysDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (eulerMap prior s (3 * h) z)) ≤ ENNReal.ofReal (ℓ / (2 * b))

/-- **Certificates at one new tested point `y`** (an auxiliary point of the update; its posterior is at
time `u₊ = s + 3h`): `|C_{u₊}(y)|_F ≤ ℓ L_h`, the exponential moment bound `eq:exp-moment`, and the
equal-time Jeffreys certificate `J(ν_{u₊,Z^E(u₊)}, ν_{u₊,y}) ≤ ℓ/(4𝔏₂)`.  These are the manuscript's
"when the new auxiliary tests accept"; nothing about the iterate is assumed. -/
structure RetainedCmpPointCert (z y : EuclideanSpace ℝ ι) : Prop where
  cov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) y)) ≤ ℓ * L
  exp : PosteriorExpMoment prior (s + 3 * h) y (1 / 32) (ℓ * d1)
  equal_time : jeffreysDiv (Channel.posterior prior (s + 3 * h) (eulerMap prior s (3 * h) z))
    (Channel.posterior prior (s + 3 * h) y) ≤ ENNReal.ofReal (ℓ / (4 * b))

variable {s h b d1 L ℓ}

theorem retainedCmp_testedMeanOffset_euler (z y : EuclideanSpace ℝ ι) :
    Tests.testedMeanOffset prior s (Real.exp (3 * h)) z y =
      (Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h) y -
        Channel.posteriorMean prior s z := by
  simp [Tests.testedMeanOffset, Tests.testedBaseMean, Real.log_exp]

/-- **The equal-time certificate from the mean displacement at `y`** (`eq:derived-equal-time-certificate`):
if `|ζ_E|² ≤ ℓ L_h`, `|ζ_y|² ≤ ℓ L_h` and `|y − Z^E(u₊)| ≤ δ`, then
`J(ν_{u₊,Z^E(u₊)}, ν_{u₊,y}) = v₁Δ·(ζ_y − ζ_E) ≤ 4δ√(ℓ L_h) ≤ ℓ/(8𝔏₂)`. -/
theorem retainedCmp_equalTime_of_mean {J : ℕ} {Cs cρ : ℝ}
    (hS : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ) {z y : EuclideanSpace ℝ ι}
    (hEm : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h)
      (eulerMap prior s (3 * h) z) - Channel.posteriorMean prior s z‖ ^ 2 ≤ ℓ * L)
    (hym : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h) y -
      Channel.posteriorMean prior s z‖ ^ 2 ≤ ℓ * L)
    (hdisp : ‖y - eulerMap prior s (3 * h) z‖ ≤ retainedTrajScaleDelta J b ℓ h L Cs cρ) :
    jeffreysDiv (Channel.posterior prior (s + 3 * h) (eulerMap prior s (3 * h) z))
      (Channel.posterior prior (s + 3 * h) y) ≤ ENNReal.ofReal (ℓ / (8 * b)) := by
  have hvlo : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith [hS.step_pos])
  have hvhi : Real.exp (3 * h) ≤ 2 := hS.guards.exp_lookahead
  have hb := hS.b_pos
  have hL3 : 0 ≤ ℓ * L / 3 := by have := hS.ellL_pos; positivity
  set x0 := eulerMap prior s (3 * h) z with hx0
  set Δ := y - x0 with hΔ
  have hy : x0 + Δ = y := by rw [hΔ]; abel
  have hE' : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z x0‖ ^ 2 ≤ 3 * (ℓ * L / 3) := by
    rw [retainedCmp_testedMeanOffset_euler]; linarith
  have hA' : ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (x0 + Δ)‖ ^ 2 ≤
      3 * (ℓ * L / 3) := by
    rw [hy, retainedCmp_testedMeanOffset_euler]; linarith
  have hJ := Tests.equalTime_jeffreys_le_of_mean_certificates prior s (Real.exp (3 * h)) (ℓ * L / 3)
    hvlo hvhi hL3 z x0 Δ hE' hA'
  simp only [Real.log_exp, hy] at hJ
  have hsq : 4 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt (ℓ * L / 3) = 4 * ‖Δ‖ * Real.sqrt (ℓ * L) := by
    have : Real.sqrt 3 * Real.sqrt (ℓ * L / 3) = Real.sqrt (ℓ * L) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    calc 4 * Real.sqrt 3 * ‖Δ‖ * Real.sqrt (ℓ * L / 3)
        = 4 * ‖Δ‖ * (Real.sqrt 3 * Real.sqrt (ℓ * L / 3)) := by ring
      _ = _ := by rw [this]
  have hcross := retainedCmp_cross_guard hS
  have hbound : (jeffreysDiv (Channel.posterior prior (s + 3 * h) x0)
      (Channel.posterior prior (s + 3 * h) y)).toReal ≤ ℓ / (8 * b) := by
    refine hJ.trans ?_
    rw [hsq]
    have h1 : 4 * ‖Δ‖ * Real.sqrt (ℓ * L) ≤ 4 * retainedTrajScaleDelta J b ℓ h L Cs cρ *
        Real.sqrt (ℓ * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdisp (by norm_num)) (Real.sqrt_nonneg _)
    have h2 : 4 * retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L) ≤
        4 * (ℓ / (32 * b)) := by
      calc _ = 4 * (retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by norm_num)
    have h3 : 4 * (ℓ / (32 * b)) = ℓ / (8 * b) := by field_simp; ring
    linarith
  rw [← ENNReal.ofReal_toReal (Tests.jeffreys_equalTime_ne_top prior (s + 3 * h) x0 y)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- **The starting-point KL chain** (`eq:starting-point-kl` and its remainder bound
`eq:auxiliary-kl-remainder`): `KL(ν_{s,z} ‖ ν_{u₊,y}) ≤ ℓ/𝔏₂` at a new tested point `y`, from the
Euler certificates (mixed-time Jeffreys `≤ ℓ/(2𝔏₂)`, mean displacement `|ζ_E|² ≤ ℓ L_h`), the
equal-time Jeffreys certificate at `y` (`≤ ℓ/(4𝔏₂)`) and the displacement `|y − Z^E(u₊)| ≤ δ`.  The
three terms of the identity are `KL(S‖B) ≤ J(S,B)`, `KL(B‖G) ≤ J(B,G)` and the cross term
`v₁Δ·ζ_E ≤ 2δ√(ℓ L_h) ≤ ℓ/(16𝔏₂)` (`retainedCmp_cross_guard`). -/
theorem retainedCmp_point_kl_le {J : ℕ} {Cs cρ : ℝ}
    (hS : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ) {z y : EuclideanSpace ℝ ι}
    (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z)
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
  have hJ0 : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) x0) ≤
        ENNReal.ofReal (ℓ / (2 * b)) := by
    simpa only [Real.log_exp] using hE.mixed
  have hJ1' : jeffreysDiv (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) x0)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h))) (x0 + Δ)) ≤
        ENNReal.ofReal (ℓ / (4 * b)) := by
    rw [Real.log_exp, hy]; exact hJ1
  have hk := Tests.starting_kl_le_of_jeffreys_certificates prior s (Real.exp (3 * h)) (ℓ * L / 3)
    (ℓ / (2 * b)) (ℓ / (4 * b)) hvlo hvhi hL3 z x0 Δ hE' hJ0 hJ1' (by positivity) (by positivity)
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
  have h2 : 2 * retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L) ≤ 2 * (ℓ / (32 * b)) := by
    calc _ = 2 * (retainedTrajScaleDelta J b ℓ h L Cs cρ * Real.sqrt (ℓ * L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by norm_num)
  have hsum : ℓ / (2 * b) + ℓ / (4 * b) + 2 * (ℓ / (32 * b)) ≤ ℓ / b := by
    have : ℓ / (2 * b) + ℓ / (4 * b) + 2 * (ℓ / (32 * b)) = (13 / 16) * (ℓ / b) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ ℓ / b := by positivity
    nlinarith
  have hreal : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h) y)).toReal ≤
      ℓ / b := by
    refine hk.trans ?_
    rw [hsq]
    linarith
  rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z y)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The mean displacement at the new point gives its equal-time certificate**
(`eq:derived-equal-time-certificate`): a `RetainedCmpPointCert` from the covariance, the exponential
moment, the mean displacement bound `|ζ_y|² ≤ ℓ L_h` and the displacement `|y − Z^E(u₊)| ≤ δ`
(the Euler mean displacement bound is part of `RetainedCmpEulerCert`). -/
theorem retainedCmpPointCert_of_mean {J : ℕ} {Cs cρ : ℝ}
    (hS : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ) {z y : EuclideanSpace ℝ ι}
    (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) y)) ≤ ℓ * L)
    (hexp : PosteriorExpMoment prior (s + 3 * h) y (1 / 32) (ℓ * d1))
    (hym : ‖(Real.exp (3 * h))⁻¹ • Channel.posteriorMean prior (s + 3 * h) y -
      Channel.posteriorMean prior s z‖ ^ 2 ≤ ℓ * L)
    (hdisp : ‖y - eulerMap prior s (3 * h) z‖ ≤ retainedTrajScaleDelta J b ℓ h L Cs cρ) :
    RetainedCmpPointCert prior s h b d1 L ℓ z y := by
  refine ⟨hcov, hexp, ?_⟩
  refine (retainedCmp_equalTime_of_mean prior hS hE.mean_euler hym hdisp).trans ?_
  have hb := hS.b_pos
  have hℓ : 0 ≤ ℓ := by linarith [hS.loss]
  exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)

end Certificates

/-! ### Assembly of the tested family -/

section Assembly

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {s h b d1 L ℓ Cs cρ : ℝ}

theorem retainedCmp_disp_eq (z y : EuclideanSpace ℝ ι) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z y = y - eulerMap prior s (3 * h) z := by
  rw [retainedTraj_pairDisplacement, directEulerCurve_eq_eulerMap]

/-- **Assembly of `PositiveTrajectoryTested`** for the tested family with constants
`(ℓ L_h, ℓ 𝔡₁, Q, δ)`: the covariance and exponential moment bounds at the starting point and at the `2J`
tested points, the displacements `≤ δ`, and the per-point KL bounds `≤ ℓ/𝔏₂`, whose sum over the `2J` points
is at most `Q = 2Jℓ/𝔏₂`. -/
theorem retainedCmp_tested_of_points (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    {z : EuclideanSpace ℝ ι} {y : Fin (N + 1) × Bool → EuclideanSpace ℝ ι}
    (hcs : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ ℓ * L)
    (hes : PosteriorExpMoment prior s z (1 / 32) (ℓ * d1))
    (hcy : ∀ q, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) (y q))) ≤ ℓ * L)
    (hey : ∀ q, PosteriorExpMoment prior (s + 3 * h) (y q) (1 / 32) (ℓ * d1))
    (hdisp : ∀ q, ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z (y q)‖ ≤
      retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ)
    (hkl : ∀ q, klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h) (y q)) ≤
      ENNReal.ofReal (ℓ / b)) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h) y (ℓ * L) (ℓ * d1)
      (retainedTrajScaleQ (N + 1) b ℓ) (retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ) where
  scale_pos := hS.ellL_pos
  one_le_D := hS.guards.moment_one_le
  Q_nonneg := hS.Q_nonneg
  Q_small := hS.Q_le_threshold
  delta_nonneg := hS.delta_nonneg
  time_ge := fun q => by
    show s ≤ s + 3 * h
    linarith [hS.step_pos]
  cov_start := hcs
  cov_tested := hcy
  exp_start := hes
  exp_tested := hey
  scale := fun q => by
    show Real.exp (s + 3 * h - s) ≤ 2
    rw [add_sub_cancel_left]
    exact hS.guards.exp_lookahead
  disp := hdisp
  kl := by
    have hcard : Fintype.card (Fin (N + 1) × Bool) = 2 * (N + 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    exact retainedTrajScale_kl_sum_le (J := N + 1) hS.b_pos (by linarith [hS.loss]) hcard _
      (fun q => hkl q)

end Assembly

/-! ### (a) The Euler look-ahead family -/

section EulerFamily

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ}

/-- **(a) The Euler base of the induction** (`retainedFamily_zero`).  From the starting-point certificates
and the Euler look-ahead certificates of `RetainedCmpEulerCert` (covariance, exponential moment, mean
displacement, mixed-time Jeffreys `≤ ℓ/(2𝔏₂)`), the Euler look-ahead family is tested:
`RetainedCmpTested … retainedCmpEulerField … 0` at every subinterval, with the KL budget `Q = 2Jℓ/𝔏₂` for the
`2J` auxiliary points, all equal to `Z^E(u₊)` (`retainedCmp_eulerField_auxPoint`).  This is the family
`RetainedCmpCertified.euler` used by the next-update package. -/
theorem retainedFamily_zero (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    {z : EuclideanSpace ℝ ι} (hE : RetainedCmpEulerCert prior s h b d1 L ℓ z) (i : Fin M) :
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
    refine (klDiv_le_jeffreysDiv _ _).trans (hE.mixed.trans ?_)
    exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)

end EulerFamily

end SqrtDiffusion.RetainedComparison
