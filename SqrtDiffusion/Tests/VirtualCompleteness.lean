import SqrtDiffusion.Tests.PosteriorMomentMatrixIntegral
import SqrtDiffusion.Probability.Jeffreys
import SqrtDiffusion.Channel.CovarianceThirdMoment
import SqrtDiffusion.Tests.ExactMomentTest

/-! # Virtual completeness from genuine fixed-base posterior comparisons

All compared means use the same signal `exp s • X₀`. The small Jeffreys
budgets remain on the original datum carrier; no trace bound replaces the
directional covariance bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem integral_testedBaseSignal (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (x : E) :
    (∫ y, Real.exp s • y ∂Channel.posterior prior (s + Real.log v) x) =
      testedBaseMean prior s v x := by
  rw [integral_smul]
  unfold testedBaseMean
  rw [Channel.posteriorMean_eq_smul_integral, smul_smul, Real.exp_add, Real.exp_log hv]
  congr 1
  field_simp

theorem variance_testedBaseSignal (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (x g : E) :
    variance (fun y => ⟪g, Real.exp s • y⟫) (Channel.posterior prior (s + Real.log v) x) =
      ⟪g, Posterior.gaussianMatrixLinearMap (testedBaseCovariance prior s v x) g⟫ := by
  let ν := Channel.posterior prior (s + Real.log v) x
  let U := Channel.posteriorFluctuation prior (s + Real.log v) x
  have hY : MemLp (fun y : E => Real.exp s • y) 2 ν :=
    (Channel.memLp_posterior_nat prior (s + Real.log v) x 2).const_smul (Real.exp s)
  have hU : MemLp U 2 ν := Channel.memLp_posteriorFluctuation prior _ x 2
  have hproj := hY.const_inner (𝕜 := ℝ) g
  rw [variance_eq_integral hproj.aemeasurable, integral_inner (hY.integrable (by norm_num)),
    integral_testedBaseSignal prior s v hv x]
  have he (y : E) : Real.exp s • y - testedBaseMean prior s v x = v⁻¹ • U y := by
    unfold testedBaseMean U Channel.posteriorFluctuation
    rw [smul_sub, smul_smul, Real.exp_add, Real.exp_log hv]
    have ha : v⁻¹ * (Real.exp s * v) = Real.exp s := by field_simp
    rw [ha]
  simp_rw [← inner_sub_right, he, inner_smul_right, mul_pow]
  rw [integral_const_mul]
  have hi : Integrable (fun y => ⟪U y, g⟫ • U y) ν :=
    (show MemLp (fun y => ⟪U y, g⟫ • U y) 1 ν from (hU.inner_const (𝕜 := ℝ) g).smul hU).integrable (by norm_num)
  have hc := congrArg (fun z : E => ⟪g, z⟫)
    (Channel.posteriorCovariance_apply_eq_integral_fluctuation prior (s + Real.log v) x g)
  rw [← integral_inner hi] at hc
  simp only [inner_smul_right, real_inner_comm (U _) g, ← pow_two] at hc
  have hc' : ⟪g, Channel.posteriorCovariance prior (s+Real.log v) x g⟫ =
      ∫ y, ⟪g, U y⟫^2 ∂ν := by
    rw [hc]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [real_inner_comm]
  have hm := gaussianMatrixLinearMap_smul ((v⁻¹)^2)
    (Posterior.channelCovarianceMatrix prior (s+Real.log v) x) g
  have hm' := hm.trans (congrArg (fun t : E => (v⁻¹)^2 • t)
    (gaussianMatrixLinearMap_channelCovariance prior (s+Real.log v) x g))
  calc
    _ = (v⁻¹)^2 * ⟪g, Channel.posteriorCovariance prior (s+Real.log v) x g⟫ := congrArg _ hc'.symm
    _ = ⟪g, (v⁻¹)^2 • Channel.posteriorCovariance prior (s+Real.log v) x g⟫ := (inner_smul_right _ _ _).symm
    _ = _ := congrArg (fun t : E => ⟪g, t⟫) hm'.symm

theorem variance_testedBaseSignal_le_frobenius (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (x g : E) :
    variance (fun y => ⟪g, Real.exp s • y⟫) (Channel.posterior prior (s + Real.log v) x) ≤
      Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) * ‖g‖^2 := by
  rw [variance_testedBaseSignal prior s v hv]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
    have hf := Posterior.norm_gaussianMatrixLinearMap_le_frobenius (testedBaseCovariance prior s v x) g
    nlinarith only [mul_le_mul_of_nonneg_left hf (norm_nonneg g)]))

/-- The dimension-free T1 estimate on the actual original-data posteriors. -/
theorem testedBaseMean_sub_sq_le_jeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s v w : ℝ) (hv : 0 < v) (hw : 0 < w) (x y : E)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hJ : jeffreysDiv (Channel.posterior prior (s + Real.log v) x)
      (Channel.posterior prior (s + Real.log w) y) ≤ ENNReal.ofReal ε) :
    ‖testedBaseMean prior s v x - testedBaseMean prior s w y‖^2 ≤
      4 * ε * (Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) +
        Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s w y))) := by
  let P := Channel.posterior prior (s + Real.log v) x
  let Q := Channel.posterior prior (s + Real.log w) y
  have hH := squaredHellinger_le_of_jeffreysDiv_le P Q ε hε hJ
  have h := mean_norm_sub_sq_le_four_hellinger_of_directional_variance P Q
    (fun z : E => Real.exp s • z)
    ((Channel.memLp_posterior_nat prior (s+Real.log v) x 2).const_smul (Real.exp s))
    ((Channel.memLp_posterior_nat prior (s+Real.log w) y 2).const_smul (Real.exp s))
    (Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) +
      Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s w y)))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun g => by
      have hp := variance_testedBaseSignal_le_frobenius prior s v hv x g
      have hq := variance_testedBaseSignal_le_frobenius prior s w hw y g
      change _ + _ ≤ _
      nlinarith only [hp, hq]) (hH.trans hsmall)
  rw [integral_testedBaseSignal prior s v hv x, integral_testedBaseSignal prior s w hw y] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Two virtual covariance budgets and the small actual divergence give the source 8 bound. -/
theorem testedBaseMean_sub_sq_le_virtual_budget (prior : Measure E) [IsProbabilityMeasure prior]
    (s v w : ℝ) (hv : 0 < v) (hw : 0 < w) (x y : E)
    (L L2 c0 : ℝ) (_hL : 0 ≤ L) (hL2 : 1 ≤ L2) (hc0 : 0 ≤ c0) (hc0hi : c0 ≤ 1/16)
    (hx : Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) ≤ c0 * L)
    (hy : Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s w y)) ≤ c0 * L)
    (hJ : jeffreysDiv (Channel.posterior prior (s + Real.log v) x)
      (Channel.posterior prior (s + Real.log w) y) ≤ ENNReal.ofReal (c0 / L2)) :
    ‖testedBaseMean prior s v x - testedBaseMean prior s w y‖^2 ≤ 8 * c0^2 * L / L2 := by
  have hL2pos : 0 < L2 := by linarith
  have hsmall : c0 / L2 ≤ 1/2 := by
    rw [div_le_iff₀ hL2pos]
    nlinarith only [hc0hi, hL2]
  have h := testedBaseMean_sub_sq_le_jeffreys prior s v w hv hw x y _ (by positivity) hsmall hJ
  have hb := mul_le_mul_of_nonneg_left (add_le_add hx hy) (show 0 ≤ 4*(c0/L2) by positivity)
  have he : 4*(c0/L2)*(c0*L+c0*L) = 8*c0^2*L/L2 := by ring
  exact h.trans (he ▸ hb)

theorem frobenius_testedBaseCovariance_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 1 ≤ v) (x : E) :
    Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) ≤
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := by
  rw [frobenius_testedBaseCovariance]
  have hpos : 0 < v := by linarith
  have hinv : 0 ≤ v⁻¹ := inv_nonneg.mpr hpos.le
  have hinv1 : v⁻¹ ≤ 1 := by exact (inv_le_one₀ hpos).mpr hv
  have hsq : (v⁻¹)^2 ≤ 1 := by nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg
    (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)))

theorem testedBaseMean_one (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z : E) :
    testedBaseMean prior s 1 z = Channel.posteriorMean prior s z := by
  simp [testedBaseMean]

/-- Actual normalized mixed-time mean comparison; scaling preserves dimension freedom. -/
theorem normalizedMean_sub_sq_le_jeffreys (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 0 < v) (z x : E) (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hJ : jeffreysDiv (Channel.posterior prior (s+Real.log v) x) (Channel.posterior prior s z) ≤ ENNReal.ofReal ε) :
    ‖Channel.posteriorMean prior (s+Real.log v) x - v • Channel.posteriorMean prior s z‖^2 ≤
      4*ε*(Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) x)) +
        v^2*Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z))) := by
  have hJ' : jeffreysDiv (Channel.posterior prior (s+Real.log v) x)
      (Channel.posterior prior (s+Real.log 1) z) ≤ ENNReal.ofReal ε := by simpa using hJ
  have h := testedBaseMean_sub_sq_le_jeffreys prior s v 1 hv (by norm_num) x z ε hε hsmall hJ'
  rw [testedBaseMean_one, frobenius_testedBaseCovariance] at h
  have hbase1 : Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s 1 z)) =
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) := by
    simp only [testedBaseCovariance, inv_one, one_pow, one_smul, Real.log_one, add_zero]
  rw [hbase1] at h
  have hscaled := mul_le_mul_of_nonneg_left h (sq_nonneg v)
  have he : Channel.posteriorMean prior (s+Real.log v) x - v • Channel.posteriorMean prior s z =
      v • (testedBaseMean prior s v x - Channel.posteriorMean prior s z) := by
    unfold testedBaseMean
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hv, mul_pow]
  convert hscaled using 1
  field_simp

theorem virtual_secondMoment_margin (L L2 c0 : ℝ) (hL : 0 ≤ L) (hL2 : 1 ≤ L2)
    (hc0 : 0 ≤ c0) (hc0hi : c0 ≤ 1/16) :
    c0*L + 32*c0^2*L/L2 ≤ 3*L/16 ∧ 3*L/16 ≤ L/4 := by
  have hpos : 0 < L2 := by linarith
  have hc : 32*c0^2 ≤ 1/8 := by nlinarith
  have hs : 32*c0^2*L/L2 ≤ L/8 := by
    rw [div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_right hc hL
    have hscale := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ L/8 by positivity)
    nlinarith only [hmul, hscale]
  constructor
  · nlinarith only [hs, mul_le_mul_of_nonneg_right hc0hi hL]
  · linarith

/-- Original virtual covariance and Jeffreys hypotheses yield actual Euler and
auxiliary mean and second-moment certificates. The tolerance may be below one. -/
theorem virtual_secondMoment_completeness (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 1 ≤ v) (z xE xAux : E)
    (L L2 c0 : ℝ) (hL : 0 ≤ L) (hL2 : 1 ≤ L2) (hc0 : 0 ≤ c0) (hc0hi : c0 ≤ 1/16)
    (hz : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ c0*L)
    (hE : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) xE)) ≤ c0*L)
    (hAux : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) xAux)) ≤ c0*L)
    (hJ0 : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) xE) ≤ ENNReal.ofReal (c0/L2))
    (hJ1 : jeffreysDiv (Channel.posterior prior (s+Real.log v) xE)
      (Channel.posterior prior (s+Real.log v) xAux) ≤ ENNReal.ofReal (c0/L2)) :
    ‖testedMeanOffset prior s v z xE‖^2 ≤ 8*c0^2*L/L2 ∧
    ‖testedMeanOffset prior s v z xAux‖^2 ≤ 32*c0^2*L/L2 ∧
    Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z xE)) ≤ L/4 ∧
    Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s v z xAux)) ≤ L/4 := by
  have hvpos : 0 < v := by linarith
  have hzbase : Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s 1 z)) ≤ c0*L := by
    simpa only [testedBaseCovariance, inv_one, one_pow, one_smul, Real.log_one, add_zero] using hz
  have hEbase := (frobenius_testedBaseCovariance_le prior s v hv xE).trans hE
  have hAuxbase := (frobenius_testedBaseCovariance_le prior s v hv xAux).trans hAux
  have hJ0' : jeffreysDiv (Channel.posterior prior (s+Real.log 1) z)
      (Channel.posterior prior (s+Real.log v) xE) ≤ ENNReal.ofReal (c0/L2) := by simpa using hJ0
  have hEuler := testedBaseMean_sub_sq_le_virtual_budget prior s 1 v (by norm_num) hvpos z xE
    L L2 c0 hL hL2 hc0 hc0hi hzbase hEbase hJ0'
  rw [testedBaseMean_one, norm_sub_rev] at hEuler
  change ‖testedMeanOffset prior s v z xE‖^2 ≤ _ at hEuler
  have hDiff := testedBaseMean_sub_sq_le_virtual_budget prior s v v hvpos hvpos xE xAux
    L L2 c0 hL hL2 hc0 hc0hi hEbase hAuxbase hJ1
  have htriangle : ‖testedMeanOffset prior s v z xAux‖ ≤
      ‖testedBaseMean prior s v xE - testedBaseMean prior s v xAux‖ +
        ‖testedMeanOffset prior s v z xE‖ := by
    have he : testedMeanOffset prior s v z xAux =
      -(testedBaseMean prior s v xE - testedBaseMean prior s v xAux) + testedMeanOffset prior s v z xE := by
      unfold testedMeanOffset
      abel
    rw [he]
    simpa only [norm_neg] using norm_add_le
      (-(testedBaseMean prior s v xE - testedBaseMean prior s v xAux)) (testedMeanOffset prior s v z xE)
  have hAuxmean : ‖testedMeanOffset prior s v z xAux‖^2 ≤ 32*c0^2*L/L2 := by
    calc
      _ ≤ 2*‖testedBaseMean prior s v xE - testedBaseMean prior s v xAux‖^2 +
          2*‖testedMeanOffset prior s v z xE‖^2 := by
        nlinarith [sq_nonneg (‖testedBaseMean prior s v xE - testedBaseMean prior s v xAux‖ -
          ‖testedMeanOffset prior s v z xE‖), norm_nonneg (testedMeanOffset prior s v z xAux),
          norm_nonneg (testedBaseMean prior s v xE - testedBaseMean prior s v xAux),
          norm_nonneg (testedMeanOffset prior s v z xE)]
      _ ≤ 2*(8*c0^2*L/L2)+2*(8*c0^2*L/L2) := add_le_add
        (mul_le_mul_of_nonneg_left hDiff (by norm_num)) (mul_le_mul_of_nonneg_left hEuler (by norm_num))
      _ = _ := by ring
  have hbudget : 0 ≤ c0^2*L/L2 := by positivity
  have hmargin := virtual_secondMoment_margin L L2 c0 hL hL2 hc0 hc0hi
  have hEA := (testedSecondMomentMatrix_certificates prior s v z xE).2.2
  have hAuxA := (testedSecondMomentMatrix_certificates prior s v z xAux).2.2
  have hEulerLarge : ‖testedMeanOffset prior s v z xE‖^2 ≤ 32*c0^2*L/L2 := by
    apply hEuler.trans
    convert mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ 32 by norm_num) hbudget using 1 <;> ring
  refine ⟨hEuler, hAuxmean, ?_, ?_⟩
  · exact (hEA.trans (add_le_add hEbase hEulerLarge)).trans (hmargin.1.trans hmargin.2)
  · exact (hAuxA.trans (add_le_add hAuxbase hAuxmean)).trans (hmargin.1.trans hmargin.2)

/-- Actual fixed-array executed tests accept under the original virtual
certificates, on their same joint accuracy events. No independence after
acceptance is asserted. -/
theorem virtual_secondMomentTests_accept (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv : 1 ≤ v) (z xE xAux : E)
    (L L2 c0 δ : ℝ) (hL2 : 1 ≤ L2) (hc0 : 0 ≤ c0) (hc0hi : c0 ≤ 1/16)
    (hδ : 0 < δ) (hδL : δ ≤ L)
    (hz : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ c0*L)
    (hE : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) xE)) ≤ c0*L)
    (hAux : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (s+Real.log v) xAux)) ≤ c0*L)
    (hJ0 : jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s+Real.log v) xE) ≤ ENNReal.ofReal (c0/L2))
    (hJ1 : jeffreysDiv (Channel.posterior prior (s+Real.log v) xE)
      (Channel.posterior prior (s+Real.log v) xAux) ≤ ENNReal.ofReal (c0/L2))
    (N : ℕ) (gz gE gAux : Fin N → E)
    (hgoodz : gz ∉ exactMomentJointBad prior s 1 z z δ N)
    (hgoodE : gE ∉ exactMomentJointBad prior s v z xE δ N)
    (hgoodAux : gAux ∉ exactMomentJointBad prior s v z xAux δ N) :
    (exactMomentTestRun prior s 1 z z δ N gz).momentStatistic ≤ L ∧
    (exactMomentTestRun prior s v z xE δ N gE).momentStatistic ≤ L ∧
    (exactMomentTestRun prior s v z xAux δ N gAux).momentStatistic ≤ L := by
  have hL : 0 ≤ L := hδ.le.trans hδL
  have hcert := virtual_secondMoment_completeness prior s v hv z xE xAux
    L L2 c0 hL hL2 hc0 hc0hi hz hE hAux hJ0 hJ1
  have hstartEq : testedSecondMomentMatrix prior s 1 z z = Posterior.channelCovarianceMatrix prior s z := by
    ext i j
    simp only [testedSecondMomentMatrix, testedBaseCovariance, testedMeanOffset, testedBaseMean,
      inv_one, one_pow, one_smul, Real.log_one, add_zero, sub_self]
    change Posterior.channelCovarianceMatrix prior s z i j + (0:E) i * (0:E) j = _
    simp
  have hstart : Real.sqrt (Posterior.frobeniusSq (testedSecondMomentMatrix prior s 1 z z)) ≤ L/4 := by
    rw [hstartEq]
    have hc := mul_le_mul_of_nonneg_right hc0hi hL
    linarith only [hz, hc, hL]
  exact ⟨(exactMoment_soundness_completeness_of_not_bad prior s 1 z z δ L hδ hδL N gz hgoodz).2 hstart,
    (exactMoment_soundness_completeness_of_not_bad prior s v z xE δ L hδ hδL N gE hgoodE).2 hcert.2.2.1,
    (exactMoment_soundness_completeness_of_not_bad prior s v z xAux δ L hδ hδL N gAux hgoodAux).2 hcert.2.2.2⟩

end SqrtDiffusion.Tests
