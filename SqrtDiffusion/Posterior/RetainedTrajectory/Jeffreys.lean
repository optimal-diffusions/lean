import SqrtDiffusion.Posterior.RetainedTrajectory.Moments

/-!
# Real-time Jeffreys divergence and covariance traces along the retained iterate (Track C, part 4)

Retained analogues of `CoarseRealJeffreys`, `CoarseRealJeffreysTime` and
`CoarseRealCovarianceTrace`:

* `retainedTraj_exponent_representation`: the real exponent of the posterior at `(u, Z^{[k+1]}_u)`
  relative to `ν_{s,z}` is the convex combination `∑ ς_{r,±}(u) f_{r,±} + c_u ⟨r_s,U⟩` of the tested
  exponents and the Euler-offset tilt (`eq:spectral-hull` at real times);
* `retainedTraj_jeffreys_le`, `retainedTraj_jeffreys_le_time`: the Jeffreys divergence
  `𝒥(ν_{s,z}, ν_{u,Z_u})` is finite and at most
  `(2/3)((u-s)/h) Q + 1792 (17 (u-s) h B/(1/80))²`, retaining the time factor `ς(u) ≤ (u-s)/(3h)`;
* `retainedTraj_covariance_traces`, `retainedTraj_scalar_trace`: traces `tr C_s`, `tr C_u(Z_u)` and
  the scalar trace contribution `-(v_u-1)/(2v_u)(tr C_u + v_u² tr C_s)`, at most `2240 (u-s) B`
  in absolute value.
-/

noncomputable section

open MeasureTheory Set InformationTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {hN : 0 < N} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ}

section Exponent

variable (hm : Predictor.RetainedMeshHyp s h x) {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ} {u : ℝ}

include hm in
/-- The parameter `(u - s, ω_u ∑_r g_r T_r(x_ι(u)))` of the complex Euler tilt is the real
parameter `(u - s, Z^{[k+1]}_u - Z^E(u))`. -/
theorem retainedTraj_param_eq (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    (((u : ℂ) - (s : ℂ)),
      retainedHullDisplacement s (x i.castSucc) (x i.succ)
        (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) (u : ℂ)) =
      channelComplexRealParameter (u - s)
        (retainedTrajIterate prior hN s x z F k u -
          Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u) := by
  have h2 := (retainedPicard_succ_eq_euler_add_hull hN hm z (Channel.posteriorMean prior s z) F k
    i hu).2
  unfold channelComplexRealParameter
  rw [Complex.ofReal_sub, h2]

include hm in
/-- **`eq:spectral-hull` at real times (exponent form).**  For real `u ∈ I_ι`,
`f_{u}(y) = ∑_{r,±} Re ς_{r,±}(u) f_{r,±}(y) + Re c_u ⟨r_s, U(y)⟩`, where `f_u` is the exponent of
`ν_{u,Z^{[k+1]}_u}` relative to `ν_{s,z}` and `f_{r,±}` that of the tested posterior at
`x^{aux}_{ι,r,±}`. -/
theorem retainedTraj_exponent_representation (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) (y : EuclideanSpace ℝ ι) :
    channelTestedExponent prior s z u (retainedTrajIterate prior hN s x z F k u) y =
      (∑ b : Fin (N + 1) × Bool,
        (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re *
          channelTestedExponent prior s z (hullTestedTime s h b)
            (retainedTrajAux prior hN s h Cstar ρ x i z F k b) y) +
        (Predictor.hullEulerOffset s h (u : ℂ)).re *
          ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ := by
  obtain ⟨hsu, -⟩ := retainedTraj_time_bounds hm hu
  have hς := Predictor.retainedHull_totalWeight_ne_zero_of_real hh hsu
  have he := retainedHull_exponent_representation prior (N := N) s hh hC hρ (x i.castSucc)
    (x i.succ) (u : ℂ) hς z
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) y
  rw [retainedTraj_param_eq prior hm hu, channelComplexTiltExponent_real] at he
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero, trajTestedExponent] at hre
  unfold channelTestedExponent
  rw [retainedTraj_pairDisplacement]
  exact hre

end Exponent

section Jeffreys

variable {L D Q δ : ℝ}
variable (hm : Predictor.RetainedMeshHyp s h x) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
  (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar)
  {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
  (hT : RetainedTrajectoryTested prior hN s h Cstar ρ x i z F k L D Q δ)
  (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
    Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
  {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ))
include hm hh h3 hρ hρ' hC hT hc hu

/-- **Real-time Jeffreys bound for the retained iterate** (`eq:trajectory-bounds`, second entry,
retained `jeffreysDiv_coarseHullCurve_le`).  The Jeffreys divergence `𝒥(ν_{s,z}, ν_{u,Z^{[k+1]}_u})`
is finite and at most `2 ∑ Re ς_{r,±}(u) KL(ν_{s,z}‖ν_{r,±}) + 1792 (|Re c_u| B/(1/80))²`. -/
theorem retainedTraj_jeffreys_le :
    jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≠ ∞ ∧
      jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≤
      ENNReal.ofReal (2 * (∑ b : Fin (N + 1) × Bool,
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re *
            (klDiv (Channel.posterior prior s z) (Channel.posterior prior (hullTestedTime s h b)
              (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) +
        1792 * (|(Predictor.hullEulerOffset s h (u : ℂ)).re| *
          positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2) := by
  have hC0 : 0 < Cstar := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hcoef, -, hsum, -, hς3, -⟩ :=
    retainedTraj_coefficients (N := N) (Cstar := Cstar) (ρ := ρ) hm hh h3 hρ hρ' hC hu
  obtain ⟨-, -, hc3⟩ := retainedTraj_tilt_small hm hh h3 hρ hρ' hC hT.scale_pos hT.one_le_budget
    hc hu
  have hB : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hmass : ∑ b : Fin (N + 1) × Bool,
      (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re ≤ 3 / 8 := by
    rw [hsum]; linarith
  have hsmall' : 64 * |(Predictor.hullEulerOffset s h (u : ℂ)).re| *
      positiveTrajectoryBudget L D Q δ ≤ 1 / 80 := by
    have ha := Complex.abs_re_le_norm (Predictor.hullEulerOffset s h (u : ℂ))
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 64)) hB
    linarith
  exact posterior_real_hull_jeffreys_le prior hT
    (fun b => (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re)
    (fun b => hcoef.re_nonneg b) hmass (Predictor.hullEulerOffset s h (u : ℂ)).re hsmall' u
    (retainedTrajIterate prior hN s x z F k u)
    (fun y => retainedTraj_exponent_representation prior hm hh hC0 hρ0 hu y)

/-- **Time-resolved real Jeffreys bound** (`|𝒥_u| ≲ |u-s|/(h 𝔏₂)`, retained
`jeffreysDiv_coarseHullCurve_le_time`): with `∑ Re ς_{r,±}(u) = ς(u) ≤ (u-s)/(3h)` and
`|c_u| ≤ 17 (u-s) h`,
`𝒥(ν_{s,z}, ν_{u,Z_u}) ≤ (2/3)((u-s)/h) Q + 1792 (17 (u-s) h B/(1/80))²`. -/
theorem retainedTraj_jeffreys_le_time :
    jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≠ ∞ ∧
      jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≤
      ENNReal.ofReal ((2 / 3) * ((u - s) / h) * Q +
        1792 * (17 * (u - s) * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2) := by
  obtain ⟨hfin, hbound⟩ := retainedTraj_jeffreys_le prior hm hh h3 hρ hρ' hC hT hc hu
  refine ⟨hfin, hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  obtain ⟨hcoef, -, hsum, -, -, hςt⟩ :=
    retainedTraj_coefficients (N := N) (Cstar := Cstar) (ρ := ρ) hm hh h3 hρ hρ' hC hu
  have hcn : ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 17 * (u - s) * h := hcoef.c_le
  have hcRe := (Complex.abs_re_le_norm (Predictor.hullEulerOffset s h (u : ℂ))).trans hcn
  have hK (b : Fin (N + 1) × Bool) : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h b)
        (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal ≤ Q := by
    have hp : klDiv (Channel.posterior prior s z) (Channel.posterior prior (hullTestedTime s h b)
        (retainedTrajAux prior hN s h Cstar ρ x i z F k b)) ≤ ENNReal.ofReal Q :=
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans hT.kl
    simpa only [ENNReal.toReal_ofReal hT.Q_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have hweighted : (∑ b : Fin (N + 1) × Bool,
      (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re *
        (klDiv (Channel.posterior prior s z) (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) ≤ ((u - s) / (3 * h)) * Q := by
    calc _ ≤ ∑ b : Fin (N + 1) × Bool,
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re * Q :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK b) (hcoef.re_nonneg b)
      _ = (∑ b : Fin (N + 1) × Bool,
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re) * Q :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
          rw [hsum]
          exact mul_le_mul_of_nonneg_right hςt hT.Q_nonneg
  have hB : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hsq : 1792 * (|(Predictor.hullEulerOffset s h (u : ℂ)).re| *
      positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      1792 * (17 * (u - s) * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 := by
    gcongr
  have harith : 2 * (((u - s) / (3 * h)) * Q) = (2 / 3) * ((u - s) / h) * Q := by
    field_simp
  rw [← harith]
  linarith

end Jeffreys

section Traces

variable {L D Q δ : ℝ}
variable (hm : Predictor.RetainedMeshHyp s h x) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
  (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar)
  {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
  (hT : RetainedTrajectoryTested prior hN s h Cstar ρ x i z F k L D Q δ)
  (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
    Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
  {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ))
include hm hh h3 hρ hρ' hC hT hc hu

/-- The covariance traces at the starting point and along the iterate keep their physical
scaling: `tr C_s ≤ 80 B` and `tr C_u(Z_u) ≤ e^{2(u-s)} 160 (B + log 4)`. -/
theorem retainedTraj_covariance_traces :
    (0 ≤ Channel.operatorTrace (Channel.posteriorCovariance prior s z) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤
        80 * positiveTrajectoryBudget L D Q δ) ∧
    (0 ≤ Channel.operatorTrace (Channel.posteriorCovariance prior u
        (retainedTrajIterate prior hN s x z F k u)) ∧
      Channel.operatorTrace (Channel.posteriorCovariance prior u
        (retainedTrajIterate prior hN s x z F k u)) ≤
        Real.exp (u - s) ^ 2 * (160 * (positiveTrajectoryBudget L D Q δ + Real.log 4))) := by
  have hs := posteriorCovariance_trace_nonneg_le_statistic prior s s z z
  simp only [sub_self, Real.exp_zero, one_pow, one_mul] at hs
  have he := hT.common_exp.1
  have hm' := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by norm_num : (0 : ℝ) < 1 / 80) he.1 he.2
  have hb : (∫ y, channelExpMomentStatistic prior s z y ∂Channel.posterior prior s z) ≤
      80 * positiveTrajectoryBudget L D Q δ := by convert hm'.2 using 1; ring
  have htC := posteriorCovariance_trace_nonneg_le_statistic prior s u z
    (retainedTrajIterate prior hN s x z F k u)
  have htB := (retainedTraj_statistic_mean prior hm hh h3 hρ hρ' hC hT hc hu).2
  exact ⟨⟨hs.1, hs.2.trans hb⟩, htC.1,
    htC.2.trans (mul_le_mul_of_nonneg_left htB (sq_nonneg _))⟩

/-- **Scalar trace contribution** (retained `coarseHullCurve_scalar_trace`): the exact negative
contribution `-(v_u-1)/(2v_u) (tr C_u(Z_u) + v_u² tr C_s)` is at most `0` and at most
`2240 (u-s) B` in absolute value, vanishing at the starting time. -/
theorem retainedTraj_scalar_trace :
    let v := Real.exp (u - s)
    let Ct := Channel.operatorTrace (Channel.posteriorCovariance prior u
      (retainedTrajIterate prior hN s x z F k u))
    let Cs := Channel.operatorTrace (Channel.posteriorCovariance prior s z);
    -(v - 1) / (2 * v) * (Ct + v ^ 2 * Cs) ≤ 0 ∧
      abs (-(v - 1) / (2 * v) * (Ct + v ^ 2 * Cs)) ≤
        2240 * (u - s) * positiveTrajectoryBudget L D Q δ := by
  intro v Ct Cs
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  obtain ⟨⟨hCs0, hCs⟩, hCt0, hCt⟩ :=
    retainedTraj_covariance_traces prior hm hh h3 hρ hρ' hC hT hc hu
  have hv2 : Real.exp (u - s) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])).trans_eq
      (Real.exp_log (by norm_num))
  exact retainedTraj_scalar_trace_bound (by linarith) hv2 hT.one_le_budget hCs0 hCs hCt0 hCt

end Traces

end SqrtDiffusion.Posterior
