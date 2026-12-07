import SqrtDiffusion.Predictor.NovemberCenteredPotentialModulus
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform coefficient controls on a bounded complex time disk. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

private theorem exp_norm_le_e {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖Complex.exp t‖ ≤ Real.exp 1 :=
  (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ht)

theorem exp_difference_on_unit_disk {t u : ℂ} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp t - Complex.exp u‖ ≤ Real.exp 1 * ‖t-u‖ := by
  exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (s := Metric.closedBall (0:ℂ) 1)
    (fun x _ => (Complex.hasDerivAt_exp x).differentiableAt)
    (fun x hx => by
      rw [(Complex.hasDerivAt_exp x).deriv]
      exact exp_norm_le_e (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))
    (convex_closedBall _ _)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)

theorem exp_square_difference_on_unit_disk {t u : ℂ} (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖((Complex.exp t)^2-(Complex.exp u)^2)/2‖ ≤ (Real.exp 1)^2 * ‖t-u‖ := by
  rw [show ((Complex.exp t)^2-(Complex.exp u)^2)/2 =
      (Complex.exp t-Complex.exp u)*(Complex.exp t+Complex.exp u)/2 by ring,
    norm_div,norm_mul]
  have hsum := (norm_add_le (Complex.exp t) (Complex.exp u)).trans
    (add_le_add (exp_norm_le_e ht) (exp_norm_le_e hu))
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  calc
    _ ≤ (Real.exp 1 * ‖t-u‖) * (Real.exp 1 + Real.exp 1) :=
      mul_le_mul (exp_difference_on_unit_disk ht hu) hsum (norm_nonneg _) (by positivity)
    _ = _ := by ring

variable {ι : Type} [Fintype ι]

private theorem scaled_displacement_difference {t u : ℂ}
    (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    {x y : EuclideanSpace ℂ ι} {R : ℝ}
    (hy : ‖y‖ ≤ R) (hxy : ‖x-y‖ ≤ R * ‖t-u‖) :
    ‖Complex.exp t • x - Complex.exp u • y‖ ≤ 2 * Real.exp 1 * ‖t-u‖ * R := by
  rw [show Complex.exp t • x - Complex.exp u • y =
      Complex.exp t • (x-y) + (Complex.exp t-Complex.exp u) • y by
        simp only [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  calc
    _ ≤ Real.exp 1 * (R * ‖t-u‖) + (Real.exp 1 * ‖t-u‖) * R :=
      add_le_add (mul_le_mul (exp_norm_le_e ht) hxy (norm_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul (exp_difference_on_unit_disk ht hu) hy (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The concrete small-time margin used by both potential comparisons. -/
theorem potential_unit_disk_coefficients
    (v : EulerTiltParameter ι) {p c H K : ℝ} (hp : 0 ≤ p) (_hK : 0 ≤ K)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (ht : ‖v.1‖ ≤ H) (hD : ‖v.2‖ ≤ H*Real.sqrt K)
    (hsmall : 2 * p * (Real.exp 1 + (Real.exp 1)^2) * H ≤ c/4) :
      2*p*‖Complex.exp v.1-1‖ ≤ c/4 ∧
      2*p*‖Complex.exp v.1‖*‖v.2‖ ≤ c*Real.sqrt K/4 ∧
      2*p*‖((Complex.exp v.1)^2-1)/2‖ ≤ c/4 := by
  have ht1 := ht.trans hH1
  have h0 : ‖(0:ℂ)‖ ≤ 1 := by simp
  have hE := exp_difference_on_unit_disk ht1 h0
  simp only [Complex.exp_zero, sub_zero] at hE
  have hE2 := exp_square_difference_on_unit_disk ht1 h0
  simp only [Complex.exp_zero, one_pow, sub_zero] at hE2
  have hL : 2*p*Real.exp 1*H ≤ c/4 := by
    nlinarith only [hsmall, mul_nonneg (mul_nonneg (show 0 ≤ 2*p by positivity)
      (sq_nonneg (Real.exp 1))) hH]
  have hL2 : 2*p*(Real.exp 1)^2*H ≤ c/4 := by
    nlinarith only [hsmall, mul_nonneg (mul_nonneg (show 0 ≤ 2*p by positivity)
      (Real.exp_pos 1).le) hH]
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left ht
      (Real.exp_pos _).le)) (by positivity : 0 ≤ 2*p)).trans (by simpa only [mul_assoc] using hL)
  · calc
      _ ≤ (2*p*Real.exp 1)*(H*Real.sqrt K) := by
        gcongr
        exact exp_norm_le_e ht1
      _ = (2*p*Real.exp 1*H)*Real.sqrt K := by ring
      _ ≤ _ := by simpa only [div_mul_eq_mul_div] using
        mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg K)
  · exact (mul_le_mul_of_nonneg_left (hE2.trans (mul_le_mul_of_nonneg_left ht
      (sq_nonneg _))) (by positivity : 0 ≤ 2*p)).trans (by simpa only [mul_assoc] using hL2)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The true potential on a Lipschitz displacement path has a linear time
modulus at the original posterior moment scale. -/
theorem centeredPotential_time_lipschitz_on_disk (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v w : EulerTiltParameter ι) {p c K H : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (hH1 : H ≤ 1)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hRad : ∀ y ∈ ({v,w} : Set (EulerTiltParameter ι)),
      ‖y.1‖ ≤ H ∧ ‖y.2‖ ≤ H*Real.sqrt K)
    (hPath : ‖v.2-w.2‖ ≤ Real.sqrt K * ‖v.1-w.1‖)
    (hsmall : 2 * p * (Real.exp 1 + (Real.exp 1)^2) * H ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    |centeredPotential prior s z v p - centeredPotential prior s z w p| ≤
      ((12/c+12)*p*K*(2*Real.exp 1+(Real.exp 1)^2))*‖v.1-w.1‖ := by
  have hv := hRad v (by simp)
  have hw := hRad w (by simp)
  have ht := hv.1.trans hH1
  have hu := hw.1.trans hH1
  let B := 2*Real.exp 1+(Real.exp 1)^2
  let D := B*‖v.1-w.1‖
  have hB₁ : Real.exp 1 ≤ B := by unfold B; nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
  have hB₂ : 2*Real.exp 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (sq_nonneg _)
  have hB₃ : (Real.exp 1)^2 ≤ B := by unfold B; exact le_add_of_nonneg_left (by positivity)
  have hsmall' (y) (hy : y ∈ ({v,w} : Set (EulerTiltParameter ι))) :=
    potential_unit_disk_coefficients y hp hK hH hH1 (hRad y hy).1 (hRad y hy).2 hsmall
  have hsa : ‖Complex.exp v.1-Complex.exp w.1‖ ≤ D :=
    (exp_difference_on_unit_disk ht hu).trans (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
  have hsd : ‖((Complex.exp v.1)^2-(Complex.exp w.1)^2)/2‖ ≤ D :=
    (exp_square_difference_on_unit_disk ht hu).trans (mul_le_mul_of_nonneg_right hB₃ (norm_nonneg _))
  have hsw : ‖w.2‖ ≤ Real.sqrt K := hw.2.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH1 (Real.sqrt_nonneg K))
  have hsb : ‖Complex.exp v.1 • v.2 - Complex.exp w.1 • w.2‖ ≤ D*Real.sqrt K :=
    (scaled_displacement_difference ht hu hsw hPath).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)) (Real.sqrt_nonneg _))
  refine (centeredPotential_time_lipschitz prior s z v w hp hc hK
    (show 0 ≤ D by unfold D B; positivity) hTrace hsmall' hsa hsb hsd hE hBd).trans_eq ?_
  unfold D B
  ring


/-- Spatial comparison at common complex time, with the coefficient margins
discharged by the same disk bound as the time comparison. -/
theorem centeredPotential_displacement_lipschitz_on_disk (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (x y : EuclideanSpace ℂ ι) {p c K H : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (hK : 0 < K) (hH : 0 ≤ H) (hH1 : H ≤ 1) (ht : ‖t‖ ≤ H)
    (hSpace : ∀ d ∈ ({x,y} : Set (EuclideanSpace ℂ ι)), ‖d‖ ≤ H*Real.sqrt K)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hsmall : 2 * p * (Real.exp 1 + (Real.exp 1)^2) * H ≤ c/4)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    |centeredPotential prior s z (t,x) p - centeredPotential prior s z (t,y) p| ≤
      ((8/c+4)*p*Real.exp 1*Real.sqrt K)*‖x-y‖ := by
  have hmargin (d) (hd : d ∈ ({x,y} : Set (EuclideanSpace ℂ ι))) :=
    potential_unit_disk_coefficients (t,d) hp hK.le hH hH1 ht (hSpace d hd) hsmall
  have hour := hmargin x (by simp)
  refine (centeredPotential_displacement_lipschitz prior s z t x y hp hc hK hTrace
    hour.1 (fun d hd => (hmargin d hd).2.1) hour.2.2 hE hBd).trans ?_
  gcongr
  exact exp_norm_le_e (ht.trans hH1)

/-- Exact common starting point for the small-time potential estimate. -/
theorem centeredPotential_zero (s : ℝ) (z : EuclideanSpace ℝ ι) (p : ℝ) :
    centeredPotential prior s z (0,0) p = 0 := by
  unfold centeredPotential logExpMoment
  have hzero (x : EuclideanSpace ℝ ι) : centeredLikelihood prior s z (0,0) x = 0 := by
    rw [centeredLikelihood_eq_source]
    simp [complexBilinearRealDot]
  simp [centeredPotentialIntegrand, hzero]

end SqrtDiffusion.Predictor.NovemberCausal
