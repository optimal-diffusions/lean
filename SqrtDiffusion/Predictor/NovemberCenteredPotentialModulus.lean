import SqrtDiffusion.Predictor.NovemberCenteredLikelihood
import SqrtDiffusion.Predictor.NovemberLogMomentModulus

/-! Apply the log-moment envelope to the exact centered Gaussian likelihood. -/

noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def centeredPotentialIntegrand (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) (p : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  p * ((centeredLikelihood prior s z v x).re + |(centeredLikelihood prior s z v x).im|)

def centeredPotential (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) (p : ℝ) : ℝ :=
  logExpMoment (Channel.posterior prior s z) (centeredPotentialIntegrand prior s z v p)

theorem centeredPotentialIntegrand_measurable (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) (p : ℝ) : Measurable (centeredPotentialIntegrand prior s z v p) := by
  have h := centeredLikelihood_measurable prior s z v
  have hr : Measurable (fun x => (centeredLikelihood prior s z v x).re) :=
    Complex.continuous_re.measurable.comp h
  have hi : Measurable (fun x => (centeredLikelihood prior s z v x).im) :=
    Complex.continuous_im.measurable.comp h
  unfold centeredPotentialIntegrand
  simpa only [Real.norm_eq_abs, Pi.add_apply] using (hr.add hi.norm).const_mul p

private theorem signedPotential_diff_le (B W : ℂ) :
    |(B.re + |B.im|) - (W.re + |W.im|)| ≤ 2 * ‖B - W‖ := by
  have hR : |B.re - W.re| ≤ ‖B-W‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (B-W)
  have hI : |B.im - W.im| ≤ ‖B-W‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (B-W)
  rw [show B.re + |B.im| - (W.re + |W.im|) =
      (B.re - W.re) + (|B.im| - |W.im|) by ring]
  exact (abs_add_le _ _).trans (by
    have hh := (abs_abs_sub_abs_le_abs_sub B.im W.im).trans hI
    linarith only [hR, hh])

theorem centeredPotentialIntegrand_displacement_diff (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (D D' : EuclideanSpace ℂ ι) (p : ℝ) (hp : 0 ≤ p) (x : EuclideanSpace ℝ ι) :
    |centeredPotentialIntegrand prior s z (t,D) p x -
        centeredPotentialIntegrand prior s z (t,D') p x| ≤
      (2 * p * ‖Complex.exp t‖ * ‖D-D'‖) * ‖Channel.posteriorFluctuation prior s z x‖ := by
  let U := Channel.posteriorFluctuation prior s z x
  have hdiff : centeredLikelihood prior s z (t,D) x - centeredLikelihood prior s z (t,D') x =
      Complex.exp t * complexBilinearRealDot (D-D') U := by
    rw [centeredLikelihood_eq_source, centeredLikelihood_eq_source]
    have hm : complexBilinearRealDot (D-D') U =
        complexBilinearRealDot D U - complexBilinearRealDot D' U :=
      (complexBilinearRealDotCLM U).map_sub D D'
    dsimp only
    rw [hm]
    ring
  unfold centeredPotentialIntegrand
  rw [← mul_sub, abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ p * (2*‖centeredLikelihood prior s z (t,D) x -
        centeredLikelihood prior s z (t,D') x‖) :=
      mul_le_mul_of_nonneg_left (signedPotential_diff_le _ _) hp
    _ = (2 * p * ‖Complex.exp t‖) * ‖complexBilinearRealDot (D-D') U‖ := by
      rw [hdiff, norm_mul]; ring
    _ ≤ (2 * p * ‖Complex.exp t‖) * (‖D-D'‖ * ‖U‖) :=
      mul_le_mul_of_nonneg_left (norm_complexBilinearRealDot_le (D-D') U) (by positivity)
    _ = _ := by unfold U; ring

theorem centeredPotential_partition_ge_one (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p : ℝ} (hp : 0 ≤ p)
    (he : Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z v p x))
      (Channel.posterior prior s z)) :
    1 ≤ ∫ x, Real.exp (centeredPotentialIntegrand prior s z v p x)
      ∂Channel.posterior prior s z := by
  let μ := Channel.posterior prior s z
  let B := centeredLikelihood prior s z v
  let f := fun x => p * (B x).re
  obtain ⟨hB, h0⟩ := centeredLikelihood_integrable_integral_zero prior s z v
  have hRe : Integrable (fun x => (B x).re) μ := Complex.reCLM.integrable_comp hB
  have hr : (∫ x, (B x).re ∂μ) = 0 := by
    calc
      _ = Complex.reCLM (∫ x, B x ∂μ) := Complex.reCLM.integral_comp_comm hB
      _ = 0 := by rw [h0, map_zero]
  have hf : Integrable f μ := hRe.const_mul p
  have hf0 : (∫ x, f x ∂μ) = 0 := by unfold f; rw [integral_const_mul, hr, mul_zero]
  have hle (x) : f x ≤ centeredPotentialIntegrand prior s z v p x :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hp
  have hfi : Integrable (fun x => Real.exp (f x)) μ := he.mono'
    (Real.continuous_exp.measurable.comp
      ((Complex.continuous_re.measurable.comp (centeredLikelihood_measurable prior s z v)).const_mul p)
    ).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (hle x))
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ fun x => Set.mem_univ (f x)) hf hfi
  rw [hf0, Real.exp_zero] at hj
  exact hj.trans (integral_mono hfi he fun x => Real.exp_le_exp.mpr (hle x))

/-- Direct displacement modulus for the true November posterior potential.
The envelope with radius proportional to the square root of the starting
moment scale yields the source dimension dependence. -/
theorem centeredPotential_displacement_lipschitz_of_envelope (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (D D' : EuclideanSpace ℂ ι) {p a M : ℝ}
    (hp : 0 ≤ p) (ha : 0 < a) (hM : 0 ≤ M)
    (he : ∀ δ ∈ ({D,D'} : Set (EuclideanSpace ℂ ι)),
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,δ) p x +
        a * ‖Channel.posteriorFluctuation prior s z x‖)) (Channel.posterior prior s z) ∧
      logExpMoment (Channel.posterior prior s z)
        (fun x => centeredPotentialIntegrand prior s z (t,δ) p x +
          a * ‖Channel.posteriorFluctuation prior s z x‖) ≤ M) :
    |centeredPotential prior s z (t,D) p - centeredPotential prior s z (t,D') p| ≤
      ((2 * p * ‖Complex.exp t‖ * ‖D-D'‖)/a) * M := by
  let μ := Channel.posterior prior s z
  let Q := fun x => ‖Channel.posteriorFluctuation prior s z x‖
  have hVi (δ) (hd : δ ∈ ({D,D'} : Set (EuclideanSpace ℂ ι))) :
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,δ) p x)) μ :=
    (he δ hd).1.mono'
      (Real.continuous_exp.measurable.comp
        (centeredPotentialIntegrand_measurable prior s z (t,δ) p)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg ha.le (norm_nonneg _))))
  have hD : D ∈ ({D,D'} : Set (EuclideanSpace ℂ ι)) := by simp
  have hD' : D' ∈ ({D,D'} : Set (EuclideanSpace ℂ ι)) := by simp
  exact logExpMoment_abs_sub_le_of_envelope μ (Q := Q)
    (by positivity) ha hM (fun x => norm_nonneg _)
    (hVi D hD) (hVi D' hD') (he D hD).1 (he D' hD').1
    (centeredPotential_partition_ge_one prior s z (t,D) hp (hVi D hD))
    (centeredPotential_partition_ge_one prior s z (t,D') hp (hVi D' hD'))
    (he D hD).2 (he D' hD').2
    (centeredPotentialIntegrand_displacement_diff prior s z t D D' p hp)


private theorem log_envelope_of_source_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V T : Ω → ℝ} {c K b : ℝ}
    (hV : Measurable V)
    (hE : Integrable (fun x => Real.exp (c*T x)) μ)
    (hBd : (∫ x, Real.exp (c*T x) ∂μ) ≤ Real.exp K)
    (hle : ∀ x, V x ≤ c*T x+b) :
    Integrable (fun x => Real.exp (V x)) μ ∧ logExpMoment μ V ≤ K+b := by
  let W := fun x => Real.exp b * Real.exp (c*T x)
  have hW : Integrable W μ := hE.const_mul _
  have hp (x) : Real.exp (V x) ≤ W x := by
    unfold W
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hle x]
  have hVi := hW.mono' (Real.continuous_exp.measurable.comp hV).aestronglyMeasurable
    (ae_of_all _ fun x => by
      change ‖Real.exp (V x)‖ ≤ W x
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hp x)
  refine ⟨hVi, ?_⟩
  have hpos : (0:ℝ) < ∫ x, Real.exp (V x) ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (V x)).le) hVi).2
      (by
        have hS : Function.support (fun x => Real.exp (V x)) = Set.univ := by
          ext x
          simp [Function.mem_support, Real.exp_ne_zero]
        rw [hS]
        simp)
  have hInt := integral_mono hVi hW hp
  change (∫ x, Real.exp (V x) ∂μ) ≤ ∫ x, Real.exp b * Real.exp (c*T x) ∂μ at hInt
  rw [integral_const_mul] at hInt
  have hh := hInt.trans (mul_le_mul_of_nonneg_left hBd (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm b K] at hh
  unfold logExpMoment
  simpa only [Real.log_exp] using Real.log_le_log hpos hh

private theorem centeredPotential_linear_majorant (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) (p : ℝ) (hp : 0 ≤ p) (x : EuclideanSpace ℝ ι) :
    let U := Channel.posteriorFluctuation prior s z x
    centeredPotentialIntegrand prior s z v p x ≤
      (2*p*‖Complex.exp v.1-1‖)*|⟪z-Channel.posteriorMean prior s z,U⟫| +
      (2*p*‖Complex.exp v.1‖*‖v.2‖)*‖U‖ +
      (2*p*‖((Complex.exp v.1)^2-1)/2‖)*
        (‖U‖^2+|Matrix.trace (channelCovarianceMatrix prior s z)|) := by
  let U := Channel.posteriorFluctuation prior s z x
  let R := ⟪z-Channel.posteriorMean prior s z,U⟫
  let T := Matrix.trace (channelCovarianceMatrix prior s z)
  let B := centeredLikelihood prior s z v x
  let a := Complex.exp v.1-1
  let b := Complex.exp v.1
  let d := ((Complex.exp v.1)^2-1)/2
  have hB : B = a*(R:ℂ)+b*complexBilinearRealDot v.2 U-d*((‖U‖^2-T:ℝ):ℂ) :=
    centeredLikelihood_eq_source prior s z v x
  have hS : B.re+|B.im| ≤ 2*‖B‖ := by
    have h := signedPotential_diff_le B 0
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, add_zero, sub_zero] at h
    exact (le_abs_self _).trans h
  have hnorm : ‖B‖ ≤ ‖a‖*|R| + ‖b‖*(‖v.2‖*‖U‖) + ‖d‖*(‖U‖^2+|T|) := by
    rw [hB]
    refine (norm_sub_le _ _).trans ?_
    have hxy := norm_add_le (a*(R:ℂ)) (b*complexBilinearRealDot v.2 U)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hxy
    have hxy' := hxy.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_complexBilinearRealDot_le v.2 U) (norm_nonneg b)) _)
    have htail : |‖U‖^2-T| ≤ ‖U‖^2+|T| := by
      have hh := abs_add_le (‖U‖ ^ (2:ℕ)) (-T)
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg U) 2), abs_neg] at hh
      simpa only [sub_eq_add_neg] using hh
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add hxy' (mul_le_mul_of_nonneg_left htail (norm_nonneg d))
  change p * (B.re+|B.im|) ≤ _
  calc
    _ ≤ p*(2*‖B‖) := mul_le_mul_of_nonneg_left hS hp
    _ ≤ p*(2*(‖a‖*|R| + ‖b‖*(‖v.2‖*‖U‖) + ‖d‖*(‖U‖^2+|T|))) := by gcongr
    _ = _ := by dsimp only [a,b,d,R,T]; ring

/-- Derive the common displacement envelope from the source P1 moment and
small explicit bounds on the three likelihood coefficients. -/
theorem centeredPotential_displacement_envelope (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p c K : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hA : 2*p*‖Complex.exp v.1-1‖ ≤ c/4)
    (hD : 2*p*‖Complex.exp v.1‖*‖v.2‖ ≤ c*Real.sqrt K/4)
    (hB : 2*p*‖((Complex.exp v.1)^2-1)/2‖ ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let a := c*Real.sqrt K/4
    let V := fun x => centeredPotentialIntegrand prior s z v p x +
      a*‖Channel.posteriorFluctuation prior s z x‖
    Integrable (fun x => Real.exp (V x)) (Channel.posterior prior s z) ∧
      logExpMoment (Channel.posterior prior s z) V ≤ K+c*K/2 := by
  dsimp only
  let a := c*Real.sqrt K/4
  have hUm := measurable_channelComplexTilt_signal prior s z
  refine log_envelope_of_source_moment (Channel.posterior prior s z)
    ((centeredPotentialIntegrand_measurable prior s z v p).add (hUm.norm.const_mul a))
    hE hBd fun x => ?_
  let U := Channel.posteriorFluctuation prior s z x
  let r := ‖U‖
  let n := |⟪z-Channel.posteriorMean prior s z,U⟫|
  have hsq : 2 * (Real.sqrt K*r) ≤ K + r^2 := by
    nlinarith only [sq_nonneg (Real.sqrt K-r), Real.sq_sqrt hK]
  have hlin : 2*a*r ≤ (c/4)*(K+r^2) := by
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c/4 by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hA (abs_nonneg ⟪z-Channel.posteriorMean prior s z,U⟫)
  have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg U)
  have h₃ := mul_le_mul_of_nonneg_right hB (add_nonneg (sq_nonneg r)
    (abs_nonneg (Matrix.trace (channelCovarianceMatrix prior s z))))
  have h₄ := mul_le_mul_of_nonneg_left hTrace (show 0 ≤ c/4 by positivity)
  have hm := centeredPotential_linear_majorant prior s z v p hp x
  dsimp only at hm
  change _ + a*r ≤ c*(r^2+n)+c*K/2
  change _ ≤ _ * n + _ * r + _ * (r^2 + _) at hm
  change _ ≤ _ * n at h₁
  change _ ≤ a * r at h₂
  change _ ≤ _ * (r^2 + _) at h₃
  nlinarith only [hm,h₁,h₂,h₃,h₄,hlin, mul_nonneg hc.le (sq_nonneg r),
    mul_nonneg hc.le (show 0 ≤ n by exact abs_nonneg _)]


/-- The two endpoint envelopes are obtained from the same starting moment,
rather than from the values that the Picard exclusion is testing. -/
theorem centeredPotential_displacement_lipschitz (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (D D' : EuclideanSpace ℂ ι) {p c K : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (hK : 0 < K) (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hA : 2*p*‖Complex.exp t-1‖ ≤ c/4)
    (hD : ∀ δ ∈ ({D,D'} : Set (EuclideanSpace ℂ ι)),
      2*p*‖Complex.exp t‖*‖δ‖ ≤ c*Real.sqrt K/4)
    (hB : 2*p*‖((Complex.exp t)^2-1)/2‖ ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    |centeredPotential prior s z (t,D) p - centeredPotential prior s z (t,D') p| ≤
      ((8/c+4)*p*‖Complex.exp t‖*Real.sqrt K)*‖D-D'‖ := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hh := centeredPotential_displacement_lipschitz_of_envelope prior s z t D D' hp
    (show 0 < c*Real.sqrt K/4 by positivity) (show 0 ≤ K+c*K/2 by positivity)
    (fun δ hδ => centeredPotential_displacement_envelope prior s z (t,δ) hp hc
      hK.le hTrace hA (hD δ hδ) hB hE hBd)
  refine hh.trans_eq ?_
  have hbalance : K+c*K/2 = Real.sqrt K * Real.sqrt K * (1+c/2) := by
    rw [← pow_two, Real.sq_sqrt hK.le]
    ring
  rw [hbalance]
  field_simp
  ring


/-- Dimension-scaled time envelope. The statistic uses the base posterior
at the fixed start, not a time-dependent law. -/
theorem centeredPotential_time_envelope (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p c K : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hA : 2*p*‖Complex.exp v.1-1‖ ≤ c/4)
    (hD : 2*p*‖Complex.exp v.1‖*‖v.2‖ ≤ c*Real.sqrt K/4)
    (hB : 2*p*‖((Complex.exp v.1)^2-1)/2‖ ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let Q := fun x => eulerTiltStatistic (z-Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z x) + K
    let V := fun x => centeredPotentialIntegrand prior s z v p x + (c/4)*Q x
    Integrable (fun x => Real.exp (V x)) (Channel.posterior prior s z) ∧
      logExpMoment (Channel.posterior prior s z) V ≤ K+c*K := by
  dsimp only
  let a := c*Real.sqrt K/4
  let r₀ := z-Channel.posteriorMean prior s z
  let Uf := Channel.posteriorFluctuation prior s z
  let Q := fun x => eulerTiltStatistic r₀ (Uf x)+K
  have hU : Measurable Uf := measurable_channelComplexTilt_signal prior s z
  have hQ : Measurable Q := by
    have hn : Measurable (fun x => ⟪r₀,Uf x⟫) := by fun_prop
    have ha : Measurable (fun x => |⟪r₀,Uf x⟫|) := by simpa [Real.norm_eq_abs] using hn.norm
    exact ((hU.norm.pow_const 2).add ha).add measurable_const
  refine log_envelope_of_source_moment (Channel.posterior prior s z)
    ((centeredPotentialIntegrand_measurable prior s z v p).add (hQ.const_mul (c/4)))
    hE hBd fun x => ?_
  let U := Uf x
  let r := ‖U‖
  let n := |⟪r₀,U⟫|
  have hsq : 2 * (Real.sqrt K*r) ≤ K + r^2 := by
    nlinarith only [sq_nonneg (Real.sqrt K-r), Real.sq_sqrt hK]
  have hlin : a*r ≤ (c/8)*(K+r^2) := by
    unfold a
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c/8 by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hA (show 0 ≤ n from abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg U)
  have h₃ := mul_le_mul_of_nonneg_right hB (add_nonneg (sq_nonneg r)
    (abs_nonneg (Matrix.trace (channelCovarianceMatrix prior s z))))
  have h₄ := mul_le_mul_of_nonneg_left hTrace (show 0 ≤ c/4 by positivity)
  have hm := centeredPotential_linear_majorant prior s z v p hp x
  dsimp only at hm
  change _ + (c/4)*(r^2+n+K) ≤ c*(r^2+n)+c*K
  change _ ≤ _ * n + _ * r + _ * (r^2 + _) at hm
  change _ ≤ a * r at h₂
  nlinarith only [hm,h₁,h₂,h₃,h₄,hlin, mul_nonneg hc.le (sq_nonneg r),
    mul_nonneg hc.le (show 0 ≤ n from abs_nonneg _),mul_nonneg hc.le hK]

/-- Variation of the exact source integrand from three endpoint coefficient
bounds. This is used on time segments after bounding the scaled displacement. -/
theorem centeredPotentialIntegrand_time_diff (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v w : EulerTiltParameter ι) {p K D : ℝ} (hp : 0 ≤ p)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (ha : ‖Complex.exp v.1 - Complex.exp w.1‖ ≤ D)
    (hb : ‖Complex.exp v.1 • v.2 - Complex.exp w.1 • w.2‖ ≤ D*Real.sqrt K)
    (hc : ‖((Complex.exp v.1)^2-(Complex.exp w.1)^2)/2‖ ≤ D)
    (x : EuclideanSpace ℝ ι) :
    |centeredPotentialIntegrand prior s z v p x - centeredPotentialIntegrand prior s z w p x| ≤
      (3*p*D)*(eulerTiltStatistic (z-Channel.posteriorMean prior s z)
        (Channel.posteriorFluctuation prior s z x)+K) := by
  let U := Channel.posteriorFluctuation prior s z x
  let r := ‖U‖
  let R := ⟪z-Channel.posteriorMean prior s z,U⟫
  let T := Matrix.trace (channelCovarianceMatrix prior s z)
  let a := Complex.exp v.1 - Complex.exp w.1
  let b := Complex.exp v.1 • v.2 - Complex.exp w.1 • w.2
  let d := ((Complex.exp v.1)^2-(Complex.exp w.1)^2)/2
  let B := centeredLikelihood prior s z v x
  let W := centeredLikelihood prior s z w x
  have hs : B-W = a*(R:ℂ)+complexBilinearRealDot b U-d*((r^2-T:ℝ):ℂ) := by
    unfold B W a b d
    rw [centeredLikelihood_eq_source,centeredLikelihood_eq_source]
    have hm := (complexBilinearRealDotCLM U).map_sub (Complex.exp v.1 • v.2) (Complex.exp w.1 • w.2)
    change complexBilinearRealDot
      (Complex.exp v.1 • v.2 - Complex.exp w.1 • w.2) U = _ at hm
    rw [hm]
    change _ = _ + (complexBilinearRealDot (Complex.exp v.1 • v.2) U -
      complexBilinearRealDot (Complex.exp w.1 • w.2) U) - _
    simp only [complexBilinearRealDot_smul]
    dsimp only [R,r,U,T]
    ring
  have htail : |r^2-T| ≤ r^2+K := by
    have hh := abs_add_le (r ^ (2:ℕ)) (-T)
    rw [abs_of_nonneg (sq_nonneg r),abs_neg] at hh
    exact (by simpa only [sub_eq_add_neg] using hh : |r^2-T| ≤ r^2+|T|).trans
      (add_le_add_right hTrace _)
  have hn : ‖B-W‖ ≤ D*|R| + D*(Real.sqrt K * r) + D*(r^2+K) := by
    rw [hs]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := norm_add_le (a*(R:ℂ)) (complexBilinearRealDot b U)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h₁
    have hb' : ‖complexBilinearRealDot b U‖ ≤ D*(Real.sqrt K*r) := by
      calc
        _ ≤ ‖b‖*r := norm_complexBilinearRealDot_le b U
        _ ≤ (D*Real.sqrt K)*r := mul_le_mul_of_nonneg_right hb (norm_nonneg U)
        _ = _ := by ring
    have hd' : ‖d‖*|r^2-T| ≤ D*(r^2+K) :=
      mul_le_mul hc htail (abs_nonneg _) hD
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (h₁.trans (add_le_add
      (mul_le_mul_of_nonneg_right ha (abs_nonneg R)) hb')) hd'
  have hsq : 2*(Real.sqrt K*r) ≤ K+r^2 := by
    nlinarith only [sq_nonneg (Real.sqrt K-r),Real.sq_sqrt hK]
  unfold centeredPotentialIntegrand
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  change p*|(B.re+|B.im|)-(W.re+|W.im|)| ≤ 3*p*D*(r^2+|R|+K)
  calc
    _ ≤ p*(2*‖B-W‖) := mul_le_mul_of_nonneg_left (signedPotential_diff_le _ _) hp
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*p by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ p*D by positivity)
      nlinarith only [h₁,h₂,mul_nonneg (show 0 ≤ p*D by positivity) (abs_nonneg R)]


/-- Time change of the retained potential with the exact starting law
and moment scale. The three differences can be bounded by a common
multiple of the time separation for the Picard path. -/
theorem centeredPotential_time_lipschitz (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v w : EulerTiltParameter ι) {p c K D : ℝ} (hp : 0 ≤ p)
    (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hSmall : ∀ y ∈ ({v,w} : Set (EulerTiltParameter ι)),
      2*p*‖Complex.exp y.1-1‖ ≤ c/4 ∧
      2*p*‖Complex.exp y.1‖*‖y.2‖ ≤ c*Real.sqrt K/4 ∧
      2*p*‖((Complex.exp y.1)^2-1)/2‖ ≤ c/4)
    (ha : ‖Complex.exp v.1 - Complex.exp w.1‖ ≤ D)
    (hb : ‖Complex.exp v.1 • v.2 - Complex.exp w.1 • w.2‖ ≤ D*Real.sqrt K)
    (hd : ‖((Complex.exp v.1)^2-(Complex.exp w.1)^2)/2‖ ≤ D)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    |centeredPotential prior s z v p - centeredPotential prior s z w p| ≤
      (12/c+12)*p*K*D := by
  let μ := Channel.posterior prior s z
  let Q := fun x => eulerTiltStatistic (z-Channel.posteriorMean prior s z)
    (Channel.posteriorFluctuation prior s z x)+K
  have hQ (x : EuclideanSpace ℝ ι) : 0 ≤ Q x := add_nonneg (eulerTiltStatistic_nonneg _ _) hK
  have hh (y) (hy : y ∈ ({v,w} : Set (EulerTiltParameter ι))) :=
    centeredPotential_time_envelope prior s z y hp hc hK hTrace (hSmall y hy).1
      (hSmall y hy).2.1 (hSmall y hy).2.2 hE hBd
  have hv : v ∈ ({v,w} : Set (EulerTiltParameter ι)) := by simp
  have hw : w ∈ ({v,w} : Set (EulerTiltParameter ι)) := by simp
  have hi (y) (hy : y ∈ ({v,w} : Set (EulerTiltParameter ι))) :
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z y p x)) μ :=
    (hh y hy).1.mono'
      (Real.continuous_exp.measurable.comp
        (centeredPotentialIntegrand_measurable prior s z y p)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (by positivity) (hQ x))))
  have hm := logExpMoment_abs_sub_le_of_envelope μ (Q := Q)
    (show 0 ≤ 3*p*D by positivity) (show 0 < c/4 by positivity)
    (show 0 ≤ K+c*K by positivity) hQ (hi v hv) (hi w hw) (hh v hv).1 (hh w hw).1
    (centeredPotential_partition_ge_one prior s z v hp (hi v hv))
    (centeredPotential_partition_ge_one prior s z w hp (hi w hw))
    (hh v hv).2 (hh w hw).2
    (centeredPotentialIntegrand_time_diff prior s z v w hp hK hD hTrace ha hb hd)
  refine hm.trans_eq ?_
  field_simp
  ring

end SqrtDiffusion.Predictor.NovemberCausal
