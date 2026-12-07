import SqrtDiffusion.Posterior.EulerTiltCovariance

/-! Persistence of the exponential moment under real weighted recentering. -/

noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Exact real recentering estimate; the residual norm never appears. -/
theorem eulerTiltStatistic_recenter_le (r Δ ζ U : EuclideanSpace ℝ ι) :
    eulerTiltStatistic (r + Δ - ζ) (U - ζ) ≤
      3 * eulerTiltStatistic r U + 4 * ‖ζ‖ ^ 2 + ‖Δ‖ ^ 2 + |⟪r, ζ⟫| := by
  have hn : ‖U - ζ‖ ≤ ‖U‖ + ‖ζ‖ := norm_sub_le _ _
  have hn2 : ‖U - ζ‖ ^ 2 ≤ 2 * ‖U‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
    nlinarith [norm_nonneg (U - ζ), norm_nonneg U, norm_nonneg ζ, sq_nonneg (‖U‖ - ‖ζ‖)]
  have hri : |⟪r, U - ζ⟫| ≤ |⟪r, U⟫| + |⟪r, ζ⟫| := by
    rw [inner_sub_right]
    exact abs_sub _ _
  have hdi : |⟪Δ, U - ζ⟫| ≤ ‖Δ‖ * (‖U‖ + ‖ζ‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hzi : |⟪ζ, U - ζ⟫| ≤ ‖ζ‖ * (‖U‖ + ‖ζ‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hinner : |⟪r + Δ - ζ, U - ζ⟫| ≤
      |⟪r, U⟫| + |⟪r, ζ⟫| + ‖Δ‖ * (‖U‖ + ‖ζ‖) + ‖ζ‖ * (‖U‖ + ‖ζ‖) := by
    rw [inner_sub_left, inner_add_left]
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hri hdi) hzi)
  unfold eulerTiltStatistic
  nlinarith [sq_nonneg (‖Δ‖ - ‖U‖), sq_nonneg (‖Δ‖ - ‖ζ‖),
    sq_nonneg (‖ζ‖ - ‖U‖), abs_nonneg ⟪r, U⟫]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → EuclideanSpace ℝ ι}

/-- The squared full statistic, needed for the residual-inner-product mean, has a true integral. -/
theorem integrable_eulerTiltStatistic_sq (r : EuclideanSpace ℝ ι) (hU : Measurable U)
    {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ) :
    Integrable (fun x => (eulerTiltStatistic r (U x)) ^ 2) μ := by
  simpa only [Real.rpow_two] using integrable_rpow_of_exponential (measurable_eulerTiltStatistic r hU)
    (fun x => eulerTiltStatistic_nonneg r (U x)) (p := 2) (by norm_num) hc hexp

/-- The full statistic has squared moment at most 20K²/c². -/
theorem integral_eulerTiltStatistic_sq_le [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    (∫ x, (eulerTiltStatistic r (U x)) ^ 2 ∂μ) ≤ 20 * K ^ 2 / c ^ 2 := by
  have h := integral_rpow_mul_exp_le_split (measurable_const.mul (measurable_eulerTiltStatistic r hU))
    (fun x => mul_nonneg hc.le (eulerTiltStatistic_nonneg r (U x)))
    (p := 2) (a := 1 / 2) (b := 0) (R := 2 * K) (K := K)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by simpa using hexp) (by simpa using hmoment)
  simp only [zero_mul, Real.exp_zero, mul_one, Real.rpow_two, Pi.mul_apply, mul_pow] at h
  have heq : K - (1 / 2) * (2 * K) = 0 := by ring
  rw [heq, Real.exp_zero, mul_one, integral_const_mul] at h
  norm_num [momentFactor] at h
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  nlinarith [sq_nonneg K]

/-- A real L² weight has a genuinely integrable vector mean and its norm has the local scale. -/
theorem real_weighted_mean_eulerTilt_bound [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {w : Ω → ℝ} (hw : MemLp w 2 μ)
    (hwsq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 4) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => w x • U x) μ ∧ ‖∫ x, w x • U x ∂μ‖ ^ 2 ≤ 20 * K / c := by
  have hUL2 := memLp_eulerTilt_signal_two r hU hc hexp
  have hi : Integrable (fun x => ‖w x‖ * ‖U x‖) μ := hw.norm.integrable_mul hUL2.norm
  have hiV : Integrable (fun x => w x • U x) μ := by
    apply hi.mono' (hw.aestronglyMeasurable.smul hU.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => (norm_smul (w x) (U x)).le)
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp w (ENNReal.ofReal (2 : ℝ)) μ by simpa using hw)
    (show MemLp (fun x => ‖U x‖) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hUL2.norm)
  simp only [Real.norm_eq_abs, abs_norm, Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hmean : ‖∫ x, w x • U x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ) := by
    have h := norm_integral_le_integral_norm (μ := μ) (fun x => w x • U x)
    simp only [norm_smul] at h
    exact h.trans hCS
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hmean 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))] at hsquare
  have hUbound := integral_norm_sq_eulerTilt_signal_le r hU hK hc hexp hmoment
  have h := hsquare.trans (mul_le_mul hwsq hUbound (integral_nonneg (fun x => sq_nonneg _)) (by norm_num))
  refine ⟨hiV, h.trans ?_⟩
  have hKc : 0 ≤ K / c := by positivity
  have heq : 4 * (4 * K / c) = 16 * (K / c) := by ring
  rw [heq]
  calc
    _ ≤ 20 * (K / c) := by nlinarith
    _ = _ := by ring

/-- The residual-inner-product mean is bounded using Θ, with no residual norm assumption. -/
theorem real_weighted_mean_residual_eulerTilt_bound [IsProbabilityMeasure μ]
    (r : EuclideanSpace ℝ ι) (hU : Measurable U) {w : Ω → ℝ} (hw : MemLp w 2 μ)
    (hwsq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 4) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    |⟪r, ∫ x, w x • U x ∂μ⟫| ≤ 10 * K / c := by
  have hΘ := (memLp_two_iff_integrable_sq (measurable_eulerTiltStatistic r hU).aestronglyMeasurable).2
    (integrable_eulerTiltStatistic_sq r hU hc hexp)
  have hi : Integrable (fun x => ‖w x‖ * eulerTiltStatistic r (U x)) μ := hw.norm.integrable_mul hΘ
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖w x‖) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hw.norm)
    (show MemLp (fun x => eulerTiltStatistic r (U x)) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hΘ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, norm_norm,
    Real.norm_of_nonneg (eulerTiltStatistic_nonneg r _)] at hCS
  have hsqrtw : Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num; simpa only [Real.norm_eq_abs, sq_abs] using hwsq)
  have hsqrtΘ : Real.sqrt (∫ x, (eulerTiltStatistic r (U x)) ^ 2 ∂μ) ≤ 5 * K / c := by
    apply (Real.sqrt_le_left (by positivity)).2
    apply (integral_eulerTiltStatistic_sq_le r hU hK hc hexp hmoment).trans
    have heq : (5 * K / c) ^ 2 = 25 * K ^ 2 / c ^ 2 := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K]) (sq_nonneg c)
  have hb : (∫ x, ‖w x‖ * eulerTiltStatistic r (U x) ∂μ) ≤ 10 * K / c :=
    (hCS.trans (mul_le_mul hsqrtw hsqrtΘ (Real.sqrt_nonneg _) (by norm_num))).trans_eq (by ring)
  have hiV := (real_weighted_mean_eulerTilt_bound r hU hw hwsq hK hc hexp hmoment).1
  have heq := integral_inner (𝕜 := ℝ) hiV r
  have hpoint (x : Ω) : ‖⟪r, w x • U x⟫‖ ≤ ‖w x‖ * eulerTiltStatistic r (U x) := by
    rw [inner_smul_right, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _)
  have hiInnerNorm : Integrable (fun x => ‖⟪r, w x • U x⟫‖) μ := by
    apply hi.mono' (((Continuous.inner continuous_const continuous_id).comp_aestronglyMeasurable
      (hw.aestronglyMeasurable.smul hU.aestronglyMeasurable)).norm)
    exact Filter.Eventually.of_forall (fun x => by simpa only [norm_norm] using hpoint x)
  rw [← heq]
  exact (norm_integral_le_integral_norm (μ := μ) (fun x => ⟪r, w x • U x⟫)).trans
    ((integral_mono hiInnerNorm hi hpoint).trans hb)

/-- Genuine weighted shifted exponential persistence, using the actual weighted Bochner mean. -/
theorem real_weighted_recentered_exponential_bound [IsProbabilityMeasure μ]
    (r Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ ≤ 1) (hU : Measurable U) {w : Ω → ℝ}
    (hwm : Measurable w) (hw : MemLp w 2 μ) (hwsq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 4)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let ζ := ∫ x, w x • U x ∂μ
    Integrable (fun x => w x * Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ))) μ ∧
    (∫ x, w x * Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂μ) ≤
      Real.exp ((17 + c) * K) := by
  let ζ := ∫ x, w x • U x ∂μ
  let F := fun x => Real.exp ((c / 2) * eulerTiltStatistic r (U x))
  let G := fun x => Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ))
  let C := Real.exp (15 * K + c / 6)
  have hζ := (real_weighted_mean_eulerTilt_bound r hU hw hwsq hK hc hexp hmoment).2
  have hrζ := real_weighted_mean_residual_eulerTilt_bound r hU hw hwsq hK hc hexp hmoment
  have hΔsq : ‖Δ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Δ]
  have hstat (x : Ω) : eulerTiltStatistic (r + Δ - ζ) (U x - ζ) ≤
      3 * eulerTiltStatistic r (U x) + 90 * K / c + 1 := by
    have h := eulerTiltStatistic_recenter_le r Δ ζ (U x)
    change ‖ζ‖ ^ 2 ≤ 20 * K / c at hζ
    change |⟪r, ζ⟫| ≤ 10 * K / c at hrζ
    have heq : 4 * (20 * K / c) + 10 * K / c = 90 * K / c := by ring
    nlinarith
  have hG (x : Ω) : G x ≤ C * F x := by
    dsimp [G, C, F]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hstat x) (by positivity : 0 ≤ c / 6)
    have heq : (c / 6) * (90 * K / c) = 15 * K := by field_simp; ring
    nlinarith
  have hFsq (x : Ω) : F x ^ 2 = Real.exp (c * eulerTiltStatistic r (U x)) := by
    dsimp [F]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hFL2 : MemLp F 2 μ := (memLp_two_iff_integrable_sq
      (((measurable_eulerTiltStatistic r hU).const_mul (c / 2)).exp.aestronglyMeasurable)).2
    (hexp.congr (Filter.Eventually.of_forall (fun x => (hFsq x).symm)))
  have hbase : Integrable (fun x => ‖w x‖ * F x) μ := hw.norm.integrable_mul hFL2
  have hGm : Measurable G := ((measurable_eulerTiltStatistic (r + Δ - ζ) (hU.sub_const ζ)).const_mul (c / 6)).exp
  have hweighted : Integrable (fun x => w x * G x) μ := by
    apply (hbase.const_mul C).mono' (hwm.mul hGm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖w x * G x‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ G x from Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)).trans_eq (by ring))
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖w x‖) (ENNReal.ofReal (2 : ℝ)) μ by simpa using hw.norm)
    (show MemLp F (ENNReal.ofReal (2 : ℝ)) μ by simpa using hFL2)
  have hFnonneg (x : Ω) : 0 ≤ F x := Real.exp_nonneg _
  simp only [norm_norm, Real.norm_of_nonneg (hFnonneg _), Real.rpow_two,
    ← Real.sqrt_eq_rpow] at hCS
  have hsqrtw : Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2
      (by norm_num; simpa only [Real.norm_eq_abs, sq_abs] using hwsq)
  have hFmoment : (∫ x, F x ^ 2 ∂μ) ≤ Real.exp K := by simpa only [hFsq] using hmoment
  have hrootexp : Real.sqrt (Real.exp K) = Real.exp (K / 2) := by
    have hs := Real.sq_sqrt (Real.exp_nonneg K)
    have he : (Real.exp (K / 2)) ^ 2 = Real.exp K := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    nlinarith [Real.sqrt_nonneg (Real.exp K), Real.exp_pos (K / 2)]
  have hsqrtF : Real.sqrt (∫ x, F x ^ 2 ∂μ) ≤ Real.exp (K / 2) :=
    (Real.sqrt_le_sqrt hFmoment).trans_eq hrootexp
  have hbasebound : (∫ x, ‖w x‖ * F x ∂μ) ≤ 2 * Real.exp (K / 2) :=
    hCS.trans (mul_le_mul hsqrtw hsqrtF (Real.sqrt_nonneg _) (by norm_num))
  have hintbound : (∫ x, w x * G x ∂μ) ≤ C * (2 * Real.exp (K / 2)) := by
    apply (integral_mono hweighted (hbase.const_mul C) (fun x => ?_)).trans
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hbasebound (Real.exp_nonneg _)
    · calc
        w x * G x ≤ ‖w x‖ * G x := mul_le_mul_of_nonneg_right (Real.le_norm_self _) (Real.exp_nonneg _)
        _ ≤ ‖w x‖ * (C * F x) := mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)
        _ = _ := by ring
  refine ⟨hweighted, hintbound.trans ?_⟩
  have htwoone : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp K := htwoone.trans (Real.exp_le_exp.mpr hK)
  calc
    C * (2 * Real.exp (K / 2)) ≤ C * (Real.exp K * Real.exp (K / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (15 * K + c / 6 + K + K / 2) := by dsimp [C]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((17 + c) * K) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- The real positive normalized weight defines an actual probability; its actual recentered
mean and shifted exponential moment are identified before changing measures. -/
theorem positiveWeightMeasure_recentered_exponential_bound [IsProbabilityMeasure μ]
    (r Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ ≤ 1) (hU : Measurable U) {w : Ω → ℝ}
    (hwm : Measurable w) (hw : MemLp w 2 μ) (hwsq : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 4)
    (hwnonneg : ∀ᵐ x ∂μ, 0 ≤ w x) (hwnorm : (∫ x, w x ∂μ) = 1)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (hexp : Integrable (fun x => Real.exp (c * eulerTiltStatistic r (U x))) μ)
    (hmoment : (∫ x, Real.exp (c * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp K) :
    let ν := positiveWeightMeasure μ w
    let ζ := ∫ x, U x ∂ν
    IsProbabilityMeasure ν ∧ Integrable U ν ∧
    Integrable (fun x => Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ))) ν ∧
    (∫ x, Real.exp ((c / 6) * eulerTiltStatistic (r + Δ - ζ) (U x - ζ)) ∂ν) ≤
      Real.exp ((17 + c) * K) := by
  let ν := positiveWeightMeasure μ w
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_positiveWeightMeasure w (hw.integrable (by norm_num)) hwnonneg hwnorm
  have hiV := (real_weighted_mean_eulerTilt_bound r hU hw hwsq hK hc hexp hmoment).1
  have hiU : Integrable U ν := integrable_positiveWeightMeasure_of_weighted w U hwm hwnonneg hiV
  have hmean : (∫ x, U x ∂ν) = ∫ x, w x • U x ∂μ :=
    integral_positiveWeightMeasure_eq_weighted w U hwm hwnonneg
  obtain ⟨hi, hb⟩ := real_weighted_recentered_exponential_bound r Δ hΔ hU hwm hw hwsq hK hc hexp hmoment
  let F := fun x => Real.exp ((c / 6) * eulerTiltStatistic
    (r + Δ - ∫ y, w y • U y ∂μ) (U x - ∫ y, w y • U y ∂μ))
  have hiF : Integrable F ν := integrable_positiveWeightMeasure_of_weighted w F hwm hwnonneg hi
  have hF := integral_positiveWeightMeasure_eq_weighted w F hwm hwnonneg
  refine ⟨hprob, hiU, ?_, ?_⟩
  · change Integrable (fun x => Real.exp ((c / 6) * eulerTiltStatistic
      (r + Δ - ∫ y, U y ∂ν) (U x - ∫ y, U y ∂ν))) ν
    rw [hmean]
    exact hiF
  · rw [hmean]
    change (∫ x, F x ∂ν) ≤ _
    rw [hF]
    exact hb

end SqrtDiffusion.Posterior
