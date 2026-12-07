import SqrtDiffusion.Posterior.RetainedTrajectory.Control
import SqrtDiffusion.Posterior.ChannelCovarianceTraceMoment
import SqrtDiffusion.Posterior.ExponentialMomentMean

/-!
# Real-time moments along the retained Picard iterate (Track C, part 3)

Retained analogues of `CoarseHullReal`/`CoarseRealMoment`/`CoarseRealCovarianceTrace`:

* `retainedTraj_displacement_le`: `|Z^{[k+1]}_u - Z^E(u)| ≤ (ω_u/ω_{u₊}) δ/C_* ≤ δ/C_*`;
* `retainedTraj_exp_statistic`, `retainedTraj_statistic_mean`: the common-centre exponential moment
  and the mean of `Θ_s = |U|² + |r_s·U|` under `ν_{u,Z_u}`;
* `retainedTraj_exp_moment`: the exponential moment bound `eq:exp-moment` at `(u, Z^{[k+1]}_u)`;
* `retainedTraj_covariance`: `|C_u(Z^{[k+1]}_u)|_F ≤ 632 L`;
* `retainedTraj_mean_offset`: the direction-wise mean offset bound
  `⟨v, ζ_u⟩² ≤ v_u² M' ⟨C_s v, v⟩` (`ζ_u = m_u(Z_u) - v_u m_s`);
* `retainedTraj_remainder_le_time`: the `(u-s)/h`-resolved remainder;
* `retainedTraj_covariance_traces`, `retainedTraj_scalar_trace`: trace bounds.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Generic real-time identities -/

section Generic

/-- The covariance `C_u(x)` is `e^{2(u-s)}` times the covariance of `Y_s` under `ν_{u,x}`
(whatever the centering `m_s(z)` of the fluctuation). -/
theorem channelCovarianceMatrix_eq_exp_sq_mul_realCentered (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    channelCovarianceMatrix prior u x = fun i j => Real.exp (u - s) ^ 2 *
      realCenteredSecondMoment (Channel.posterior prior u x)
        (Channel.posteriorFluctuation prior s z) i j := by
  have h := realCenteredSecondMoment_signal_posterior prior s u x
  have hfirst : ∀ i, Integrable (fun y => (Real.exp s • y) i) (Channel.posterior prior u x) :=
    fun i => (memLp_real_coordinate _ (memLp_signal_posterior prior s u x) i).integrable
      (by norm_num)
  have h' := realCenteredSecondMoment_sub_const (μ := Channel.posterior prior u x)
    (fun y => Real.exp s • y) (Channel.posteriorMean prior s z) hfirst
  have heq : Channel.posteriorFluctuation prior s z =
      fun y => Real.exp s • y - Channel.posteriorMean prior s z := rfl
  funext i j
  rw [heq, h', h]
  have e : Real.exp (u - s) ^ 2 * Real.exp (s - u) ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add]
    simp
  calc channelCovarianceMatrix prior u x i j
      = (Real.exp (u - s) ^ 2 * Real.exp (s - u) ^ 2) * channelCovarianceMatrix prior u x i j := by
        rw [e, one_mul]
    _ = _ := by ring

/-- The mean of the centered fluctuation `U = Y_s - m_s(z)` under `ν_{u,x}` is the tested mean
offset `e^{s-u} m_u(x) - m_s(z)`. -/
theorem realCoordinateMean_fluctuation_posterior (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    realCoordinateMean (Channel.posterior prior u x) (Channel.posteriorFluctuation prior s z) =
      testedMeanOffset prior s z u x := by
  have hfirst : ∀ i, Integrable (fun y => (Real.exp s • y) i) (Channel.posterior prior u x) :=
    fun i => (memLp_real_coordinate _ (memLp_signal_posterior prior s u x) i).integrable
      (by norm_num)
  have heq : Channel.posteriorFluctuation prior s z =
      fun y => Real.exp s • y - Channel.posteriorMean prior s z := rfl
  rw [heq, realCoordinateMean_sub_const _ _ hfirst, realCoordinateMean_signal_posterior]
  rfl

/-- The centered mean `m_u(x) - e^{u-s} m_s(z)` is `e^{u-s}` times the tested mean offset. -/
theorem posteriorMean_sub_scale_eq (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    Channel.posteriorMean prior u x - Real.exp (u - s) • Channel.posteriorMean prior s z =
      Real.exp (u - s) • testedMeanOffset prior s z u x := by
  unfold testedMeanOffset
  rw [smul_sub, smul_smul, ← Real.exp_add]
  have : u - s + (s - u) = 0 := by ring
  rw [this]
  simp

end Generic

/-! ### Scalar trace estimate -/

section ScalarTrace

/-- The negative scalar contribution `-(v-1)/(2v) (C_t + v² C_s)` of the covariance traces is at
most `0` and vanishes linearly at the starting time: it is at most `2240 τ B` in absolute value. -/
theorem retainedTraj_scalar_trace_bound {τ B Cs Ct : ℝ} (hτ0 : 0 ≤ τ) (hv2 : Real.exp τ ≤ 2)
    (hB : 1 ≤ B) (hCs0 : 0 ≤ Cs) (hCs : Cs ≤ 80 * B) (hCt0 : 0 ≤ Ct)
    (hCt : Ct ≤ Real.exp τ ^ 2 * (160 * (B + Real.log 4))) :
    -(Real.exp τ - 1) / (2 * Real.exp τ) * (Ct + Real.exp τ ^ 2 * Cs) ≤ 0 ∧
      |-(Real.exp τ - 1) / (2 * Real.exp τ) * (Ct + Real.exp τ ^ 2 * Cs)| ≤ 2240 * τ * B := by
  set v := Real.exp τ with hvdef
  have hv : 0 < v := Real.exp_pos _
  have hv1 : 1 ≤ v := Real.one_le_exp hτ0
  have hvSq : v ^ 2 ≤ 4 := by nlinarith
  have hlog : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcost : Ct + v ^ 2 * Cs ≤ 2240 * B := by
    have hμ : 0 ≤ 160 * (B + Real.log 4) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      positivity
    have hCt' : Ct ≤ 4 * (160 * (B + Real.log 4)) :=
      hCt.trans (mul_le_mul_of_nonneg_right hvSq hμ)
    have hCs' : v ^ 2 * Cs ≤ 4 * (80 * B) := mul_le_mul hvSq hCs hCs0 (by positivity)
    nlinarith
  have hsum : 0 ≤ Ct + v ^ 2 * Cs := add_nonneg hCt0 (mul_nonneg (sq_nonneg _) hCs0)
  have hfactor : (v - 1) / (2 * v) ≤ τ := by
    apply (div_le_iff₀ (by positivity)).2
    have hex := Real.add_one_le_exp (-τ)
    have hinv : Real.exp (-τ) = 1 / v := by rw [hvdef, Real.exp_neg, one_div]
    rw [hinv] at hex
    have hm := mul_le_mul_of_nonneg_left hex hv.le
    field_simp at hm
    nlinarith
  have hfac0 : 0 ≤ (v - 1) / (2 * v) := div_nonneg (by linarith) (by positivity)
  have hnonpos : -(v - 1) / (2 * v) * (Ct + v ^ 2 * Cs) ≤ 0 := by
    rw [neg_div, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hfac0 hsum)
  refine ⟨hnonpos, ?_⟩
  rw [abs_of_nonpos hnonpos, neg_div, neg_mul, neg_neg]
  calc _ ≤ τ * (2240 * B) := mul_le_mul hfactor hcost hsum hτ0
    _ = _ := by ring

end ScalarTrace

variable {N M : ℕ} {hN : 0 < N} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ}

section Moments

variable {L D Q δ : ℝ}
variable (hm : Predictor.RetainedMeshHyp s h x) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
  (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar)
  {i : Fin M} {z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
  (hT : RetainedTrajectoryTested prior hN s h Cstar ρ x i z F k L D Q δ)
  (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
    Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
  {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ))

include hm hh hC hρ hT hu in
/-- **Displacement of the iterate from the Euler curve.**  The auxiliary points are at distance at
most `δ` from `Z^E(u₊)`; the iterate is `Z^E(u) + ω_u ∑_r g_r T_r(x_ι(u))` and
`‖x^{aux}_{r,±} - Z^E(u₊)‖ = ω_{u₊} C_* J ρ^r ‖g_r‖`, so
`|Z^{[k+1]}_u - Z^E(u)| ≤ (ω_u/ω_{u₊}) δ/C_* ≤ δ/C_*`. -/
theorem retainedTraj_displacement_le :
    ‖retainedTrajIterate prior hN s x z F k u -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u‖ ≤
      Real.sinh (u - s) / Real.sinh (3 * h) * (δ / Cstar) := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  have hC0 : 0 < Cstar := by linarith
  have hab : x i.castSucc < x i.succ := hm.strictMono (Fin.castSucc_lt_succ)
  set g := retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i with hg
  have h1 := (retainedPicard_succ_eq_euler_add_hull hN hm z (Channel.posteriorMean prior s z) F k
    i hu).1
  have hdiff : retainedTrajIterate prior hN s x z F k u -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u =
      Real.sinh (u - s) • Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ) g u := by
    have h1' : retainedTrajIterate prior hN s x z F k u =
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u +
          Real.sinh (u - s) • Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ) g u := h1
    rw [h1']
    abel
  have hs0 : 0 < Real.sinh (3 * h) := Real.sinh_pos_iff.mpr (by linarith)
  have hsu0 : 0 ≤ Real.sinh (u - s) := (Real.sinh_nonneg_iff).mpr (by linarith)
  -- bound on each coefficient
  have hgr : ∀ r : Fin (N + 1), ‖g r‖ ≤ δ / (Real.sinh (3 * h) * Cstar * ((N + 1 : ℕ) : ℝ)) := by
    intro r
    have hd := hT.disp (r, true)
    change ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
      (retainedHullAuxPoint prior s h Cstar ρ z g (r, true))‖ ≤ δ at hd
    rw [retainedHullAuxPoint_displacement] at hd
    unfold retainedHullAuxDisplacement at hd
    rw [norm_smul] at hd
    have hρr : 1 ≤ ρ ^ (r : ℕ) := one_le_pow₀ hρ
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hsign : ‖hullAuxSign true * (Real.sinh (3 * h) *
        (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ)))‖ =
        Real.sinh (3 * h) * (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ)) := by
      simp only [hullAuxSign, ↓reduceIte, one_mul]
      rw [Real.norm_of_nonneg]
      positivity
    rw [hsign] at hd
    rw [le_div_iff₀ (by positivity)]
    have hmul : Real.sinh (3 * h) * Cstar * ((N + 1 : ℕ) : ℝ) * ‖g r‖ ≤
        Real.sinh (3 * h) * (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ)) * ‖g r‖ := by
      have : Real.sinh (3 * h) * Cstar * ((N + 1 : ℕ) : ℝ) * 1 ≤
          Real.sinh (3 * h) * Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) :=
        mul_le_mul_of_nonneg_left hρr (by positivity)
      nlinarith [norm_nonneg (g r)]
    nlinarith [norm_nonneg (g r)]
  -- bound on the reconstruction
  have hrec : ‖Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ) g u‖ ≤
      δ / (Real.sinh (3 * h) * Cstar) := by
    unfold Predictor.chebyshevReconstruct
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r : Fin (N + 1),
        ‖(Polynomial.Chebyshev.T ℝ (r : ℕ)).eval (Predictor.panelCoordinate (x i.castSucc) (x i.succ) u) •
          g r‖ ≤ δ / (Real.sinh (3 * h) * Cstar * ((N + 1 : ℕ) : ℝ)) := by
      intro r
      rw [norm_smul, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hgr r)
      exact Polynomial.Chebyshev.abs_eval_T_real_le_one _ (Predictor.abs_panelCoordinate_le_one hab hu)
    refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    push_cast at hN0 ⊢
    apply le_of_eq
    field_simp
  rw [hdiff, norm_smul, Real.norm_of_nonneg hsu0]
  calc Real.sinh (u - s) * ‖Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ) g u‖
      ≤ Real.sinh (u - s) * (δ / (Real.sinh (3 * h) * Cstar)) :=
        mul_le_mul_of_nonneg_left hrec hsu0
    _ = _ := by field_simp

include hm hh hC hρ hT hu in
theorem retainedTraj_displacement_le_delta :
    ‖retainedTrajIterate prior hN s x z F k u -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u‖ ≤ δ / Cstar := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  have hC0 : 0 < Cstar := by linarith
  refine (retainedTraj_displacement_le prior hm hh hρ hC hT hu).trans ?_
  have hs0 : 0 < Real.sinh (3 * h) := Real.sinh_pos_iff.mpr (by linarith)
  have hle : Real.sinh (u - s) ≤ Real.sinh (3 * h) := Real.sinh_le_sinh.mpr (by linarith)
  have hδ : 0 ≤ δ := hT.delta_nonneg
  calc Real.sinh (u - s) / Real.sinh (3 * h) * (δ / Cstar)
      ≤ 1 * (δ / Cstar) := by
        gcongr
        rw [div_le_one hs0]
        exact hle
    _ = _ := one_mul _

include hm hh h3 hρ hρ' hC hT hc hu in
/-- **Common-centre exponential moment at real times** (retained `coarseHullCurve_exp_statistic`):
`E_{ν_{u,Z_u}} exp{Θ_s/160} ≤ 4 e^B`, with integrability, where
`Θ_s = |Y_s - m_s|² + |r_s·(Y_s - m_s)|` is centered at the starting point. -/
theorem retainedTraj_exp_statistic :
    Integrable (fun y => Real.exp ((1 / 160) * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ∧
    (∫ y, Real.exp ((1 / 160) * channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≤
      4 * Real.exp (positiveTrajectoryBudget L D Q δ) := by
  have hC0 : 0 < Cstar := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hν, -, -, hexp, -⟩ := retainedTraj_hullControl prior hm hh h3 hρ hρ' hC hT hc hu
  obtain ⟨-, -, hc3⟩ := retainedTraj_tilt_small hm hh h3 hρ hρ' hC hT.scale_pos hT.one_le_budget
    hc hu
  have hB := hT.one_le_budget
  have hθ : (1 / 160 : ℝ) + ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 1 / 80 := by
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (u : ℂ))]
  obtain ⟨hi, hb⟩ := hexp (1 / 160) hθ
  set w := retainedTrajDensity prior hN s h Cstar ρ x i z F k u with hw
  have hwm : Measurable w := measurable_retainedTrajDensity prior hm hh hC0 hρ0 hu
  have hw0 : ∀ y, 0 ≤ w y := retainedTraj_density_nonneg prior hm hh hC0 hρ0 hu
  rw [hν]
  refine ⟨integrable_positiveWeightMeasure_of_weighted w _ hwm (Filter.Eventually.of_forall hw0) ?_,
    ?_⟩
  · simpa only [smul_eq_mul] using hi
  · rw [integral_positiveWeightMeasure_eq_weighted w _ hwm (Filter.Eventually.of_forall hw0)]
    simpa only [smul_eq_mul] using hb

include hm hh h3 hρ hρ' hC hT hc hu in
/-- The mean of `Θ_s` under `ν_{u,Z_u}`, linear in the budget. -/
theorem retainedTraj_statistic_mean :
    Integrable (channelExpMomentStatistic prior s z)
      (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ∧
    (∫ y, channelExpMomentStatistic prior s z y
      ∂Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≤
      160 * (positiveTrajectoryBudget L D Q δ + Real.log 4) := by
  obtain ⟨hi, hb⟩ := retainedTraj_exp_statistic prior hm hh h3 hρ hρ' hC hT hc hu
  have he : 4 * Real.exp (positiveTrajectoryBudget L D Q δ) =
      Real.exp (positiveTrajectoryBudget L D Q δ + Real.log 4) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [he] at hb
  have hj := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by norm_num : (0 : ℝ) < 1 / 160) hi hb
  exact ⟨hj.1, by convert hj.2 using 1; ring⟩

include hm hh h3 hρ hρ' hC hT hc hu in
/-- **The exponential moment bound `eq:exp-moment` at real times** (`lem:trajectory-neighborhood`
(b)): at `(u, Z^{[k+1]}_u)`, with exponent `1/1920` and budget `3(B + log 4) + (δ/C_*)²`. -/
theorem retainedTraj_exp_moment :
    PosteriorExpMoment prior u (retainedTrajIterate prior hN s x z F k u) (1 / 1920)
      (3 * (positiveTrajectoryBudget L D Q δ + Real.log 4) + (δ / Cstar) ^ 2) := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  obtain ⟨hi, hb⟩ := retainedTraj_exp_statistic prior hm hh h3 hρ hρ' hC hT hc hu
  have he : 4 * Real.exp (positiveTrajectoryBudget L D Q δ) =
      Real.exp (positiveTrajectoryBudget L D Q δ + Real.log 4) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [he] at hb
  have hK : 0 ≤ positiveTrajectoryBudget L D Q δ + Real.log 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith [hT.one_le_budget]
  have hv : Real.exp (u - s) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [(Real.log_pos (by norm_num : (1:ℝ) < 2))])).trans_eq (Real.exp_log (by norm_num))
  have hδ : ‖channelPosteriorPairDisplacement prior s u z
      (retainedTrajIterate prior hN s x z F k u)‖ ≤ δ / Cstar := by
    rw [retainedTraj_pairDisplacement]
    exact retainedTraj_displacement_le_delta prior hm hh hρ hC hT hu
  have := posteriorExpMoment_of_common_centre prior s u z (retainedTrajIterate prior hN s x z F k u)
    (c₀ := 1 / 160) (K := positiveTrajectoryBudget L D Q δ + Real.log 4) (δ := δ / Cstar)
    (by norm_num) (by norm_num) hK hsu.le hv hδ hi hb
  have e : (1 / 160 : ℝ) / 12 = 1 / 1920 := by norm_num
  rw [e] at this
  exact this

include hm hh h3 hρ hρ' hC hT hc hu in
/-- **Covariance along the iterate** (`eq:trajectory-bounds`, third entry, real times):
`|C_u(Z^{[k+1]}_u)|_F ≤ 632 L`. -/
theorem retainedTraj_covariance :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (retainedTrajIterate prior hN s x z F k u))) ≤ 632 * L := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  obtain ⟨-, -, -, -, hcov, -⟩ := retainedTraj_hullControl prior hm hh h3 hρ hρ' hC hT hc hu
  rw [channelCovarianceMatrix_eq_exp_sq_mul_realCentered prior s u z,
    sqrt_frobeniusSq_const_mul, abs_of_nonneg (sq_nonneg _)]
  have hv : Real.exp (u - s) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith [(Real.log_pos (by norm_num : (1:ℝ) < 2))])).trans_eq (Real.exp_log (by norm_num))
  have hv0 := Real.exp_pos (u - s)
  have hv2 : Real.exp (u - s) ^ 2 ≤ 4 := by nlinarith
  calc Real.exp (u - s) ^ 2 * Real.sqrt (frobeniusSq (realCenteredSecondMoment
        (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u))
        (Channel.posteriorFluctuation prior s z)))
      ≤ 4 * (158 * L) := mul_le_mul hv2 hcov (Real.sqrt_nonneg _) (by norm_num)
    _ = 632 * L := by ring

include hm hh h3 hρ hρ' hC hT hc hu in
/-- **Mean offset bound** (`eq:trajectory-bounds`, fourth entry, direction-wise, real times):
for `ζ_u = m_u(Z_u) - v_u m_s(z)`, `v_u = e^{u-s}`, every direction `v` satisfies
`⟨v, ζ_u⟩² ≤ v_u² M' ⟨C_s v, v⟩`, i.e. `ζ_u ζ_uᵀ ⪯ v_u² M' C_s`, where `M'` is
`retainedTrajRemainder`. -/
theorem retainedTraj_mean_offset (v : EuclideanSpace ℝ ι) :
    ⟪v, Channel.posteriorMean prior u (retainedTrajIterate prior hN s x z F k u) -
        Real.exp (u - s) • Channel.posteriorMean prior s z⟫ ^ 2 ≤
      Real.exp (u - s) ^ 2 *
        (retainedTrajRemainder
          (∑ b : Fin (N + 1) × Bool,
            (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re)
          ‖Predictor.hullEulerOffset s h (u : ℂ)‖ (positiveTrajectoryBudget L D Q δ)
          (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (hullTestedTime s h b)
              (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) *
          ⟪Channel.posteriorCovariance prior s z v, v⟫) := by
  obtain ⟨-, -, -, -, -, hmean⟩ := retainedTraj_hullControl prior hm hh h3 hρ hρ' hC hT hc hu
  have hv := hmean v
  rw [posteriorMean_sub_scale_eq, ← realCoordinateMean_fluctuation_posterior prior s u z,
    inner_smul_right, mul_pow]
  rw [posteriorCovariance_inner_eq_fluctuation]
  have hinner : ⟪v, realCoordinateMean
      (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u))
      (Channel.posteriorFluctuation prior s z)⟫ =
      ∑ j, v j * ∫ y, Channel.posteriorFluctuation prior s z y j
        ∂Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u) := by
    simp only [PiLp.inner_apply, realCoordinateMean, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hinner]
  gcongr
  simpa only [sq] using hv

include hm hh h3 hρ hρ' hC hT hu in
/-- **Time-resolved remainder.**  Since `∑ Re ς_{r,±} = ς(u) ≤ (u-s)/(3h)`, `‖c_u‖ ≤ 17 (u-s) h` and
`J_{KL} ≤ Q`, the remainder `M'` is at most
`(32 C(2)/3) ((u-s)/h) Q + 3584 (17 (u-s) h B/(1/80))²`: linear in `(u-s)/h` plus a quadratic term
(manuscript `|u-s|/(h 𝔏₂)` with `Q ≲ 𝔏₂⁻¹`). -/
theorem retainedTraj_remainder_le_time :
    retainedTrajRemainder
        (∑ b : Fin (N + 1) × Bool,
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) b).re)
        ‖Predictor.hullEulerOffset s h (u : ℂ)‖ (positiveTrajectoryBudget L D Q δ)
        (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (hullTestedTime s h b)
            (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) ≤
      (32 * interpolationRemainderConstant 2 / 3) * ((u - s) / h) * Q +
        3584 * (17 * (u - s) * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 := by
  obtain ⟨hsu, hus⟩ := retainedTraj_time_bounds hm hu
  obtain ⟨hcoef, -, hsum, hς0, -, hςt⟩ :=
    retainedTraj_coefficients (N := N) (Cstar := Cstar) (ρ := ρ) hm hh h3 hρ hρ' hC hu
  obtain ⟨hK0, hK⟩ := retainedTraj_klSum_le prior hT
  have hB : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hC2 : 0 ≤ interpolationRemainderConstant 2 := by
    unfold interpolationRemainderConstant; positivity
  have hcn : ‖Predictor.hullEulerOffset s h (u : ℂ)‖ ≤ 17 * (u - s) * h := hcoef.c_le
  unfold retainedTrajRemainder
  rw [hsum]
  have h1 : 32 * interpolationRemainderConstant 2 * (Predictor.hullTotalWeight s h (u : ℂ)).re *
      (∑ b : Fin (N + 1) × Bool, (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h b)
          (retainedTrajAux prior hN s h Cstar ρ x i z F k b))).toReal) ≤
      32 * interpolationRemainderConstant 2 * ((u - s) / (3 * h)) * Q := by
    gcongr
  have h2 : 3584 * (‖Predictor.hullEulerOffset s h (u : ℂ)‖ *
      positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      3584 * (17 * (u - s) * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 := by
    gcongr
  have h3' : 32 * interpolationRemainderConstant 2 * ((u - s) / (3 * h)) * Q =
      (32 * interpolationRemainderConstant 2 / 3) * ((u - s) / h) * Q := by
    field_simp
  linarith

end Moments

end SqrtDiffusion.Posterior
