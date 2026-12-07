import SqrtDiffusion.Posterior.HullInterpolation

/-! # Covariance-sensitive common-centre exponential moments

The residual-offset square is integrated using covariance, rather than multiplied
by the exponential statistic's second moment. This preserves the source scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exact posterior fluctuation's directional second moment has no dimension loss. -/
theorem integral_sq_inner_fluctuation_le_covariance (u : ℝ) (x w : EuclideanSpace ℝ ι)
    {L : ℝ} (hL : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L) :
    (∫ y, ⟪w, Channel.posteriorFluctuation prior u x y⟫ ^ 2
      ∂Channel.posterior prior u x) ≤ L * ‖w‖ ^ 2 := by
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) u x u x
  have hsecond := integrable_real_coordinate_products _ hU
  have hproj := integral_weighted_projection_sq_le (μ := Channel.posterior prior u x)
    (fun _ => 1) (Channel.posteriorFluctuation prior u x) w
    (by intro i j; simpa only [one_mul] using hsecond i j)
  have hmatrix : realWeightedSecondMoment (Channel.posterior prior u x) (fun _ => 1)
      (Channel.posteriorFluctuation prior u x) = channelCovarianceMatrix prior u x := by
    rw [channelCovarianceMatrix_eq_secondMomentMatrix]
    ext i j
    simp [realWeightedSecondMoment, secondMomentMatrix]
  rw [hmatrix] at hproj
  simp only [one_mul] at hproj
  exact hproj.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))

/-- Retain the covariance scale in the residual-offset term. -/
theorem variance_inner_signal_tested_le_covariance {s u : ℝ} (hsu : s ≤ u)
    (z x : EuclideanSpace ℝ ι) {θ D L W : ℝ} (hθ : 0 < θ) (hD : 0 ≤ D)
    (hexp : PosteriorExpMoment prior u x θ D)
    (hL : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L)
    (hW : ‖channelResidualOffset prior s z u x‖ ≤ W) :
    variance (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
      (Channel.posterior prior u x) ≤ 2 * expMomentSecond θ D + 2 * L * W ^ 2 := by
  let w := channelResidualOffset prior s z u x
  let U := Channel.posteriorFluctuation prior u x
  have hg : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior u x) := (memLp_signal_posterior prior s u x).const_inner _
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) u x u x
  have hwI : Integrable (fun y => ⟪w, U y⟫ ^ 2) (Channel.posterior prior u x) :=
    (hU.const_inner w).integrable_sq
  have hΘ := hexp.integral_sq_le hθ hD
  have hwB := integral_sq_inner_fluctuation_le_covariance prior u x w hL
  have hL0 : 0 ≤ L := (Real.sqrt_nonneg _).trans hL
  have hw2 : ‖w‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
  have he : Real.exp (s-u) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have hcenter := Probability.integral_sub_const_sq_eq_variance (Channel.posterior prior u x) _ hg
    ⟪z - Channel.posteriorMean prior s z, Real.exp (s-u) • Channel.posteriorMean prior u x⟫
  have hbound : Integrable (fun y => 2 * channelExpMomentStatistic prior u x y ^ 2 +
      2 * ⟪w, U y⟫ ^ 2) (Channel.posterior prior u x) :=
    (hΘ.1.const_mul 2).add (hwI.const_mul 2)
  have hpoint (y : EuclideanSpace ℝ ι) :
      (⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
        ⟪z - Channel.posteriorMean prior s z, Real.exp (s-u) • Channel.posteriorMean prior u x⟫) ^ 2 ≤
      2 * channelExpMomentStatistic prior u x y ^ 2 + 2 * ⟪w, U y⟫ ^ 2 := by
    have hr : x - Channel.posteriorMean prior u x + w = z - Channel.posteriorMean prior s z := by
      dsimp [w, channelResidualOffset]; abel
    have hy : ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ -
        ⟪z - Channel.posteriorMean prior s z, Real.exp (s-u) • Channel.posteriorMean prior u x⟫ =
      Real.exp (s-u) * (⟪x - Channel.posteriorMean prior u x, U y⟫ + ⟪w, U y⟫) := by
      rw [← inner_add_left, hr, ← inner_sub_right, signal_sub_mean_posterior, inner_smul_right]
    have hs : ⟪x - Channel.posteriorMean prior u x, U y⟫ ^ 2 ≤
        channelExpMomentStatistic prior u x y ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold channelExpMomentStatistic eulerTiltStatistic
      dsimp [U]
      nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior u x y‖]
    rw [hy, mul_pow]
    have hb := mul_le_mul_of_nonneg_right he
      (sq_nonneg (⟪x - Channel.posteriorMean prior u x, U y⟫ + ⟪w, U y⟫))
    nlinarith [sq_nonneg (⟪x - Channel.posteriorMean prior u x, U y⟫ - ⟪w, U y⟫)]
  have hle := integral_mono ((hg.sub (memLp_const _)).integrable_sq) hbound hpoint
  simp only [Pi.sub_apply] at hle
  rw [integral_add (hΘ.1.const_mul 2) (hwI.const_mul 2), integral_const_mul,
    integral_const_mul] at hle
  have hwB' : (∫ y, ⟪w, U y⟫ ^ 2 ∂Channel.posterior prior u x) ≤ L * W ^ 2 :=
    hwB.trans (mul_le_mul_of_nonneg_left hw2 hL0)
  nlinarith [hΘ.2, sq_nonneg ((∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
    ∂Channel.posterior prior u x) -
    ⟪z - Channel.posteriorMean prior s z, Real.exp (s-u) • Channel.posteriorMean prior u x⟫)]

variable {prior}
variable {κ : Type*} {s : ℝ} {z : EuclideanSpace ℝ ι} {t : Finset κ}
  {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L J : ℝ}

/-! The existing Hellinger comparison now retains the covariance scale. -/
theorem PosteriorTestedHyp.sq_inner_residual_meanOffset_le_covariance
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D : ℝ} (hθ : 0 < θ)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D) {i : κ} (hi : i ∈ t)
    (hexp : PosteriorExpMoment prior (u i) (x i) θ D) {W : ℝ}
    (hW : ‖channelResidualOffset prior s z (u i) (x i)‖ ≤ W) :
    ⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z (u i) (x i)⟫ ^ 2 ≤
      4 * J * (3 * expMomentSecond θ D + 2 * L * W ^ 2) := by
  have hgμ : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior s z) := (memLp_signal_posterior prior s s z).const_inner _
  have hgν : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior (u i) (x i)) :=
    (memLp_signal_posterior prior s (u i) (x i)).const_inner _
  have hfin := klDiv_posterior_tested_ne_top prior s z u x i
  have hHk : squaredHellinger (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) ≤
      (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (u i) (x i))).toReal :=
    squaredHellinger_le_finite_klDiv (posterior_absolutelyContinuous_posterior prior s (u i) z (x i)) hfin
  have hHJ := hHk.trans (h.klDiv_toReal_le hi)
  have hH2 := hHJ.trans h.J_le_half
  have hmean := SqrtDiffusion.mean_sub_sq_le_four_hellinger_mul_variance_add
    (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) _ hgμ hgν hH2
  have hdiff : (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
        ∂Channel.posterior prior s z) -
      (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ ∂Channel.posterior prior (u i) (x i)) =
      -⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z (u i) (x i)⟫ := by
    have hiμ := (memLp_signal_posterior prior s s z).integrable (by norm_num)
    have hiν := (memLp_signal_posterior prior s (u i) (x i)).integrable (by norm_num)
    rw [integral_inner hiμ, integral_inner hiν, testedMeanOffset_eq, ← inner_sub_right,
      ← inner_neg_right]
    congr 1
    abel
  rw [hdiff, abs_neg, sq_abs] at hmean
  have hvμ := variance_inner_signal_start_le s z hθ hD h0
  have hvν := variance_inner_signal_tested_le_covariance prior (h.time_ge i hi) z (x i) hθ hD hexp (h.cov_tested i hi) hW
  have hvnn := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior s z)
  have hvnn' := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior (u i) (x i))
  have hHnn := squaredHellinger_nonneg (Channel.posterior prior s z)
    (Channel.posterior prior (u i) (x i))
  have hJ := h.J_nonneg
  exact hmean.trans (mul_le_mul (by linarith) (by linarith)
    (by positivity) (by linarith))

/-- Covariance-sensitive common-centre offset. -/
def sharpCommonCentreOffset (J L θ D W : ℝ) : ℝ :=
  16 * J * L + Real.sqrt (4 * J * (3 * expMomentSecond θ D + 2 * L * W ^ 2)) + W ^ 2 / 2

theorem sharpCommonCentreOffset_nonneg {J L θ D W : ℝ} (hJ : 0 ≤ J) (hL : 0 ≤ L) :
    0 ≤ sharpCommonCentreOffset J L θ D W := by
  unfold sharpCommonCentreOffset
  positivity

theorem PosteriorTestedHyp.sharp_common_exp_moment
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D V δ : ℝ} (hθ : 0 < θ)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D) {i : κ} (hi : i ∈ t)
    (hexp : PosteriorExpMoment prior (u i) (x i) θ D)
    (hV : Real.exp (u i - s) ≤ V)
    (hδ : ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ) :
    Integrable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y)
          ∂Channel.posterior prior (u i) (x i)) ≤
        Real.exp (D + 2 * θ / 5 * sharpCommonCentreOffset J L θ D (commonCentreWidth J L V δ)) := by
  have htr := hexp.transfer (h.time_ge i hi) z (x i) hθ (prior := prior)
  refine ⟨htr.1, htr.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hL := h.L_nonneg
  have hJ := h.J_nonneg
  set ζ := testedMeanOffset prior s z (u i) (x i) with hζ
  set w := channelResidualOffset prior s z (u i) (x i) with hw
  have hζ2 : ‖ζ‖ ^ 2 ≤ 8 * J * L := h.norm_sq_meanOffset_le_J hi
  have hζn : ‖ζ‖ ≤ Real.sqrt (8 * J * L) := Real.le_sqrt_of_sq_le hζ2
  have hvpos : 0 ≤ Real.exp (u i - s) := (Real.exp_pos _).le
  have hwn : ‖w‖ ≤ commonCentreWidth J L V δ := by
    have : w = Real.exp (u i - s) • ζ - channelPosteriorPairDisplacement prior s (u i) z (x i) :=
      channelResidualOffset_eq s z (u i) (x i)
    calc ‖w‖ ≤ ‖Real.exp (u i - s) • ζ‖ + ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ := by
          rw [this]; exact norm_sub_le _ _
      _ ≤ V * Real.sqrt (8 * J * L) + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvpos]
          exact add_le_add (mul_le_mul hV hζn (norm_nonneg _) ((Real.exp_pos _).le.trans hV)) hδ
      _ = _ := rfl
  have hr := h.sq_inner_residual_meanOffset_le_covariance hθ hD h0 hi hexp hwn
  have habs : |⟪z - Channel.posteriorMean prior s z, ζ⟫| ≤
      Real.sqrt (4 * J * (3 * expMomentSecond θ D + 2 * L * commonCentreWidth J L V δ ^ 2)) :=
    Real.abs_le_sqrt hr
  have hwsq : ‖w‖ ^ 2 ≤ commonCentreWidth J L V δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hwn 2
  have hB : 2 * ‖ζ‖ ^ 2 + |⟪z - Channel.posteriorMean prior s z, ζ⟫| + ‖w‖ ^ 2 / 2 ≤
      sharpCommonCentreOffset J L θ D (commonCentreWidth J L V δ) := by
    unfold sharpCommonCentreOffset
    linarith
  have hc : 0 ≤ 2 * θ / 5 := by positivity
  have := mul_le_mul_of_nonneg_left hB hc
  linarith

/-- **The common centre family.** With the hypotheses of `PosteriorTestedHyp.sharp_common_exp_moment` at
every tested point, the exponential moment bound with the common centre `m_s` and residual `r_s`
holds, with the same exponent `θ' = 2θ/5` and bound `exp D'`, `D' = D + θ' B`, under the posterior
`ν_{s,z}` and under every tested posterior `ν_{u_i,x_i}`. -/
theorem PosteriorTestedHyp.sharp_common_exp_moment_family
    (h : PosteriorTestedHyp prior s z t u x L J) {θ D V δ : ℝ} (hθ : 0 < θ)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D)
    (hexp : ∀ i ∈ t, PosteriorExpMoment prior (u i) (x i) θ D)
    (hV : ∀ i ∈ t, Real.exp (u i - s) ≤ V)
    (hδ : ∀ i ∈ t, ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ) :
    let θ' := 2 * θ / 5
    let D' := D + θ' * sharpCommonCentreOffset J L θ D (commonCentreWidth J L V δ)
    (Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior s z) ∧
      (∫ y, Real.exp (θ' * channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
        Real.exp D') ∧
    ∀ i ∈ t, Integrable (fun y => Real.exp (θ' * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (θ' * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior (u i) (x i)) ≤ Real.exp D' := by
  intro θ' D'
  refine ⟨?_, fun i hi => h.sharp_common_exp_moment hθ hD h0 hi (hexp i hi) (hV i hi) (hδ i hi)⟩
  have hm := h0.mono (θ' := θ') (by simp only [θ']; linarith)
  refine ⟨hm.1, hm.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hB := sharpCommonCentreOffset_nonneg (θ := θ) (D := D) (W := commonCentreWidth J L V δ)
    h.J_nonneg h.L_nonneg
  have : 0 ≤ θ' := by simp only [θ']; positivity
  simp only [D']
  nlinarith [mul_nonneg this hB]

end SqrtDiffusion.Posterior
