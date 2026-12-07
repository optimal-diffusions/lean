import SqrtDiffusion.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Common-center exponential moments from genuine Hellinger proximity
No reverse KL bound is recovered from Hellinger. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s u Q L : ℝ} (z x : EuclideanSpace ℝ ι)
variable (hsu : s≤u) (hQ : 0≤Q) (hQ1 : Q≤1/2) (hL : 0≤L)
variable (hc0 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤L)
variable (hc1 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))≤L)
variable (hH : squaredHellinger (Channel.posterior prior s z) (Channel.posterior prior u x)≤Q)

include hsu hQ1 hL hc0 hc1 hH in
/-- The direct Hellinger vector comparison retains the source covariance scale. -/
theorem norm_sq_testedMeanOffset_le_hellinger :
    ‖testedMeanOffset prior s z u x‖^2≤8*Q*L := by
  have hb := norm_mean_sub_sq_le_hellinger_frobenius (fun y => Real.exp s • y)
    (memLp_signal_posterior prior s s z) (memLp_signal_posterior prior s u x) hL
    (sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le prior le_rfl z hc0)
    (sqrt_frobeniusSq_realCenteredSecondMoment_signal_posterior_le prior hsu x hc1)
    (hH.trans hQ1)
  rw [testedMeanOffset_eq]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) hL)

include hsu hQ hQ1 hc1 hH in
theorem sq_inner_residual_meanOffset_le_hellinger_covariance
    {θ D : ℝ} (hθ : 0 < θ)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D)
    (hexp : PosteriorExpMoment prior u x θ D) {W : ℝ}
    (hW : ‖channelResidualOffset prior s z u x‖ ≤ W) :
    ⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z u x⟫ ^ 2 ≤
      4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2) := by
  have hgμ : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior s z) := (memLp_signal_posterior prior s s z).const_inner _
  have hgν : MemLp (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫) 2
      (Channel.posterior prior u x) :=
    (memLp_signal_posterior prior s u x).const_inner _
  have hH2 := hH.trans hQ1
  have hmean := SqrtDiffusion.mean_sub_sq_le_four_hellinger_mul_variance_add
    (Channel.posterior prior s z) (Channel.posterior prior u x) _ hgμ hgν hH2
  have hdiff : (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫
        ∂Channel.posterior prior s z) -
      (∫ y, ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫ ∂Channel.posterior prior u x) =
      -⟪z - Channel.posteriorMean prior s z, testedMeanOffset prior s z u x⟫ := by
    have hiμ := (memLp_signal_posterior prior s s z).integrable (by norm_num)
    have hiν := (memLp_signal_posterior prior s u x).integrable (by norm_num)
    rw [integral_inner hiμ, integral_inner hiν, testedMeanOffset_eq, ← inner_sub_right,
      ← inner_neg_right]
    congr 1
    abel
  rw [hdiff, abs_neg, sq_abs] at hmean
  have hvμ := variance_inner_signal_start_le s z hθ hD h0
  have hvν := variance_inner_signal_tested_le_covariance prior hsu z x hθ hD hexp hc1 hW
  have hvnn := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior s z)
  have hvnn' := variance_nonneg (fun y => ⟪z - Channel.posteriorMean prior s z, Real.exp s • y⟫)
    (Channel.posterior prior u x)
  have hHnn := squaredHellinger_nonneg (Channel.posterior prior s z)
    (Channel.posterior prior u x)
  exact hmean.trans (mul_le_mul (by linarith [hH]) (by linarith)
    (by positivity) (by linarith [hQ]))

include hsu hQ hQ1 hL hc0 hc1 hH in
theorem sharp_common_exp_moment_of_hellinger
    {θ D V δ : ℝ} (hθ : 0 < θ)
    (hD : 0 ≤ D) (h0 : PosteriorExpMoment prior s z θ D)
    (hexp : PosteriorExpMoment prior u x θ D)
    (hV : Real.exp (u - s) ≤ V)
    (hδ : ‖channelPosteriorPairDisplacement prior s u z x‖ ≤ δ) :
    Integrable (fun y => Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y))
        (Channel.posterior prior u x) ∧
      (∫ y, Real.exp (2 * θ / 5 * channelExpMomentStatistic prior s z y)
          ∂Channel.posterior prior u x) ≤
        Real.exp (D + 2 * θ / 5 * sharpCommonCentreOffset Q L θ D (commonCentreWidth Q L V δ)) := by
  have htr := hexp.transfer hsu z x hθ (prior := prior)
  refine ⟨htr.1, htr.2.trans (Real.exp_le_exp.mpr ?_)⟩
  set ζ := testedMeanOffset prior s z u x with hζ
  set w := channelResidualOffset prior s z u x with hw
  have hζ2 : ‖ζ‖ ^ 2 ≤ 8 * Q * L := norm_sq_testedMeanOffset_le_hellinger prior z x hsu hQ1 hL hc0 hc1 hH
  have hζn : ‖ζ‖ ≤ Real.sqrt (8 * Q * L) := Real.le_sqrt_of_sq_le hζ2
  have hvpos : 0 ≤ Real.exp (u - s) := (Real.exp_pos _).le
  have hwn : ‖w‖ ≤ commonCentreWidth Q L V δ := by
    have : w = Real.exp (u - s) • ζ - channelPosteriorPairDisplacement prior s u z x :=
      channelResidualOffset_eq s z u x
    calc ‖w‖ ≤ ‖Real.exp (u - s) • ζ‖ + ‖channelPosteriorPairDisplacement prior s u z x‖ := by
          rw [this]; exact norm_sub_le _ _
      _ ≤ V * Real.sqrt (8 * Q * L) + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvpos]
          exact add_le_add (mul_le_mul hV hζn (norm_nonneg _) ((Real.exp_pos _).le.trans hV)) hδ
      _ = _ := rfl
  have hr := sq_inner_residual_meanOffset_le_hellinger_covariance prior z x hsu hQ hQ1 hc1 hH hθ hD h0 hexp hwn
  have habs : |⟪z - Channel.posteriorMean prior s z, ζ⟫| ≤
      Real.sqrt (4 * Q * (3 * expMomentSecond θ D + 2 * L * commonCentreWidth Q L V δ ^ 2)) :=
    Real.abs_le_sqrt hr
  have hwsq : ‖w‖ ^ 2 ≤ commonCentreWidth Q L V δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hwn 2
  have hB : 2 * ‖ζ‖ ^ 2 + |⟪z - Channel.posteriorMean prior s z, ζ⟫| + ‖w‖ ^ 2 / 2 ≤
      sharpCommonCentreOffset Q L θ D (commonCentreWidth Q L V δ) := by
    unfold sharpCommonCentreOffset
    linarith
  have hc : 0 ≤ 2 * θ / 5 := by positivity
  have := mul_le_mul_of_nonneg_left hB hc
  linarith


include hsu hQ hQ1 hL hc0 hc1 hH in
/-- The genuine fixed-exponent common-center budget, with no KL premise. -/
theorem common_exp_moment_of_hellinger {D δ : ℝ} (hD : 1≤D) (hδ0 : 0≤δ)
    (h0 : PosteriorExpMoment prior s z (1/32) D)
    (h1 : PosteriorExpMoment prior u x (1/32) D)
    (hv : Real.exp (u-s)≤2)
    (hδ : ‖channelPosteriorPairDisplacement prior s u z x‖≤δ) :
    Integrable (fun y => Real.exp ((1/80)*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp ((1/80)*channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior u x)≤Real.exp (6*D+Q*L+δ^2) := by
  have ht := sharp_common_exp_moment_of_hellinger prior z x hsu hQ hQ1 hL hc0 hc1 hH
    (by norm_num : (0:ℝ)<1/32) (by linarith : 0≤D) h0 h1 hv hδ
  norm_num only [show (2:ℝ)*(1/32)/5=1/80 by norm_num] at ht
  refine ⟨ht.1,ht.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hb := sharpCommonCentre_budget hQ hQ1 hL hD (by norm_num : (1:ℝ)≤2)
    le_rfl hδ0
  nlinarith

end SqrtDiffusion.Posterior
