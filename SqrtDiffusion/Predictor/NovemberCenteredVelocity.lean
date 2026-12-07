import SqrtDiffusion.Predictor.NovemberWeightedFrobenius

/-! The full complex velocity is controlled by the base covariance Frobenius
norm and the squared normalized likelihood perturbation. -/

noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integral_complex_product_le_integral_sq {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq h₂
    (f := f) (g := g)
    (by convert hf using 1; norm_num)
    (by convert hg using 1; norm_num)
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Real.rpow_two, Real.sqrt_eq_rpow] using hh

omit [IsProbabilityMeasure μ] in
private theorem centered_real_coordinates (U : Ω → EuclideanSpace ℝ ι)
    (hU : Integrable U μ) (hz : (∫ x, U x ∂μ) = 0) (i : ι) :
    (∫ x, U x i ∂μ) = 0 := by
  have hh := integral_inner (𝕜 := ℝ) hU (EuclideanSpace.basisFun ι ℝ i)
  simpa only [EuclideanSpace.basisFun_inner, hz, inner_zero_right] using hh

/-- A signed density perturbation multiplies the covariance scale, not
the trace. The test direction is the complex weighted mean itself. -/
theorem complexWeightedMean_sq_le_centered_perturbation (U : Ω → EuclideanSpace ℝ ι)
    (w : Ω → ℂ) (hU : Measurable U) (hU2 : MemLp U 2 μ)
    (hz : (∫ x, U x ∂μ) = 0) (hw : MemLp w 2 μ) :
    (∑ i, ‖complexWeightedMean μ w U i‖ ^ 2) ≤
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) *
        (∫ x, ‖w x - 1‖ ^ 2 ∂μ) := by
  let ζ := complexWeightedMean μ w U
  let a : ℝ := ∑ i, ‖ζ i‖ ^ 2
  let q := fun x => complexCoordinatePairing ζ (U x)
  let F := Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hUi (i : ι) : MemLp (fun x => U x i) 2 μ := by
    simpa only [EuclideanSpace.basisFun_inner] using
      hU2.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
  have hUc (i : ι) : MemLp (fun x => (U x i : ℂ)) 2 μ := by
    exact (Complex.ofRealCLM.comp_memLp' (hUi i))
  have hf (i) : Integrable (fun x => w x * (U x i : ℂ)) μ := hw.integrable_mul (hUc i)
  have hCoord (i : ι) : Measurable (fun x => U x i) := by
    have hm : Measurable (fun x => ⟪EuclideanSpace.basisFun ι ℝ i, U x⟫) := by fun_prop
    simpa only [EuclideanSpace.basisFun_inner] using hm
  have hPair := integral_weighted_complexCoordinatePairing_mean w U hf
  have hqsec (i j) : Integrable (fun x => (1:ℝ) * (U x i * U x j)) μ := by
    have hk : Integrable (fun x => U x i * U x j) μ := (hUi i).integrable_mul (hUi j)
    simpa only [one_mul] using hk
  have hqi : Integrable (fun x => ‖q x‖^2) μ := by
    simpa only [one_mul] using integrable_weighted_complexCoordinatePairing_norm_sq
      (fun _ => (1:ℝ)) U ζ hqsec
  have hQ := (memLp_two_iff_integrable_sq_norm
    (measurable_complexCoordinatePairing U ζ hCoord).aestronglyMeasurable).2 hqi
  have hq0 : (∫ x, q x ∂μ) = 0 := by
    have uniq (i : ι) : Integrable (fun x => (1:ℂ)*(U x i:ℂ)) μ := by
      simpa only [one_mul] using (hUc i).integrable (by norm_num)
    have h := integral_weighted_complexCoordinatePairing (fun _ => (1:ℂ)) U ζ uniq
    simp only [one_mul, complexWeightedMean, integral_complex_ofReal,
      centered_real_coordinates U (hU2.integrable (by norm_num)) hz, Complex.ofReal_zero,
      mul_zero, Finset.sum_const_zero] at h
    exact h
  have hmat : realWeightedSecondMoment μ (fun _ => (1:ℝ)) U = secondMomentMatrix (μ := μ) U := by
    funext i j
    simp only [realWeightedSecondMoment, secondMomentMatrix,one_mul]
  have hqF : (∫ x, ‖q x‖ ^ 2 ∂μ) ≤ F*a := by
    simpa only [q, F, a, one_mul, hmat] using
      integral_weighted_complexCoordinatePairing_norm_sq_le (fun _ => (1:ℝ)) U ζ hqsec
  let r := fun x => w x - 1
  let J := ∫ x, ‖r x‖ ^ 2 ∂μ
  have hr : MemLp r 2 μ := hw.sub (memLp_const (1:ℂ))
  have hJ : 0 ≤ J := integral_nonneg fun x => sq_nonneg _
  have ht : (∫ x, r x * q x ∂μ) = (a:ℂ) := by
    have hP : Integrable (fun x => w x * q x) μ := hw.integrable_mul hQ
    change (∫ x, w x * q x ∂μ) = (a:ℂ) at hPair
    simp only [r, sub_mul, one_mul]
    rw [integral_sub hP (hQ.integrable (by norm_num)), hPair, hq0, sub_zero]
  have hCS := integral_complex_product_le_integral_sq hr hQ
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hCS
  have hq₀ : 0 ≤ ∫ x, ‖q x‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hA := pow_le_pow_left₀ ha hCS 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ∫ x, ‖r x‖^2 ∂μ),
    Real.sq_sqrt hq₀] at hA
  have hfin : a*a ≤ (F*J)*a := by
    calc
      _ = a^2 := by ring
      _ ≤ J * (∫ x, ‖q x‖^2 ∂μ) := hA
      _ ≤ J * (F*a) := mul_le_mul_of_nonneg_left hqF hJ
      _ = _ := by ring
  by_cases hzero : a = 0
  · change a ≤ F*J
    rw [hzero]
    positivity
  · change a ≤ F*J
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne ha (Ne.symm hzero))).1
    simpa only [mul_comm a (F*J)] using hfin


variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual complex vector field on the retained source posterior. -/
def centeredVelocity (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) :
    EuclideanSpace ℂ ι :=
  Complex.exp v.1 • WithLp.toLp 2
    (complexWeightedMean (Channel.posterior prior s z) (channelComplexTiltDensity prior s z v)
      (Channel.posteriorFluctuation prior s z))

theorem centeredLikelihood_velocity_sq (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    ‖centeredVelocity prior s z v‖^2 ≤
      (Real.exp v.1.re)^2 * (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) *
        (4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2)))) := by
  have hρ := centeredLikelihood_density_memLp_two prior s z v hp hE hBd hSmall
  have hδ := (centeredLikelihood_normalizer prior s z v hp hE hBd hSmall).2
  have hM := complexWeightedMean_sq_le_centered_perturbation
    (Channel.posteriorFluctuation prior s z) (channelComplexTiltDensity prior s z v)
    (measurable_channelComplexTilt_signal prior s z)
    (Channel.memLp_posteriorFluctuation prior s z 2)
    (Channel.integral_posteriorFluctuation prior s z) hρ
  rw [← channelCovarianceMatrix_eq_secondMomentMatrix prior s z] at hM
  unfold centeredVelocity
  rw [norm_smul,mul_pow,Complex.norm_exp,EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_left
    (hM.trans (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _))) (sq_nonneg _)


/-- The complex field restricts exactly to the physical Euler-centered
probability-flow field, with no residual normalization or scale change. -/
theorem centeredVelocity_real (s τ : ℝ) (z δ : EuclideanSpace ℝ ι) :
    centeredVelocity prior s z (channelComplexRealParameter τ δ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior (s+τ) (channelEulerPoint prior s τ z δ) -
          Real.exp τ • Channel.posteriorMean prior s z) := by
  rw [posteriorMean_channelEuler, smul_add, add_sub_cancel_left]
  rw [map_smul]
  unfold centeredVelocity
  have he : Complex.exp (channelComplexRealParameter τ δ).1 = (Real.exp τ : ℂ) := by
    simp only [channelComplexRealParameter, Complex.ofReal_exp]
  rw [he]
  change ((Real.exp τ : ℂ) • (_ : EuclideanSpace ℂ ι)) = ((Real.exp τ : ℂ) • (_ : EuclideanSpace ℂ ι))
  congr 1
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let W := fun x => Real.exp (channelEulerTiltExponent prior s τ z δ x)
  let Z := ∫ x, W x ∂μ
  have hi : Integrable (fun x => W x • U x) μ :=
    integrable_channelEuler_weighted_fluctuation prior s τ z δ
  apply PiLp.ext
  intro i
  change (∫ x, channelComplexTiltDensity prior s z (channelComplexRealParameter τ δ) x *
    (U x i : ℂ) ∂μ) = ((Z⁻¹ • (∫ x, W x • U x ∂μ)) i : ℂ)
  simp_rw [channelComplexTiltDensity_real]
  have hproj := integral_inner (𝕜 := ℝ) hi (EuclideanSpace.basisFun ι ℝ i)
  simp only [EuclideanSpace.basisFun_inner, PiLp.smul_apply, smul_eq_mul] at hproj
  change (∫ x, ((W x / Z : ℝ) : ℂ) * (U x i : ℂ) ∂μ) =
    ((Z⁻¹ • (∫ x, W x • U x ∂μ)) i : ℂ)
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, PiLp.smul_apply, smul_eq_mul]
  congr 1
  simp_rw [div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, hproj]


/-- The exact normalized bilinear covariance used in the displacement
derivative, with its rank-one contribution controlled at the same scale. -/
theorem centeredLikelihood_complex_covariance (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    let μ := Channel.posterior prior s z
    let U := Channel.posteriorFluctuation prior s z
    let ρ := channelComplexTiltDensity prior s z v
    complexFrobeniusNorm (complexCenteredSecondMoment μ ρ U) ≤
      (Real.exp 1 + 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))) *
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      Real.sqrt (∫ x, ‖U x‖ ^ 4 ∂μ) *
        Real.sqrt (Real.exp (2-p) * ((4/3:ℝ)^p * Real.exp ℓ)) := by
  dsimp only
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let ρ := channelComplexTiltDensity prior s z v
  let B := centeredLikelihood prior s z v
  let Z := ∫ x, Complex.exp (B x) ∂μ
  have hU : Measurable U := measurable_channelComplexTilt_signal prior s z
  have hU2 : MemLp U 2 μ := Channel.memLp_posteriorFluctuation prior s z 2
  have hU4 := Channel.memLp_posteriorFluctuation prior s z 4
  obtain ⟨hZ,hδ⟩ := centeredLikelihood_normalizer prior s z v hp hE hBd hSmall
  have hρLp := centeredLikelihood_density_memLp_two prior s z v hp hE hBd hSmall
  have heq : normalizedDensity μ (fun x => Complex.exp (B x)) = ρ :=
    funext (centeredLikelihood_normalized prior s z v)
  have hρ : Measurable ρ := by
    rw [← heq]
    unfold normalizedDensity
    have hm : Measurable B := centeredLikelihood_measurable prior s z v
    fun_prop
  have hn : (∫ x, ρ x ∂μ) = 1 := by
    rw [← heq]
    apply integral_normalizedDensity
    change Z ≠ 0
    intro hz
    change (3/4:ℝ) ≤ ‖Z‖ at hZ
    rw [hz,norm_zero] at hZ
    norm_num at hZ
  have hUi (i : ι) : MemLp (fun x => U x i) 2 μ := by
    simpa only [EuclideanSpace.basisFun_inner] using
      hU2.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
  have hUc (i : ι) : Measurable (fun x => U x i) := by
    have hm : Measurable (fun x => ⟪EuclideanSpace.basisFun ι ℝ i,U x⟫) := by fun_prop
    simpa only [EuclideanSpace.basisFun_inner] using hm
  have hfirst (i : ι) : Integrable (fun x => ρ x * (U x i : ℂ)) μ :=
    hρLp.integrable_mul (Complex.ofRealCLM.comp_memLp' (hUi i))
  have hRad : MemLp (fun x => ‖U x‖^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hU.norm.pow_const 2).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using hU4.integrable_norm_pow')
  have hpair (i j : ι) : MemLp (fun x => U x i*U x j) 2 μ := by
    have hcoord (x : EuclideanSpace ℝ ι) (k : ι) : ‖U x k‖ ≤ ‖U x‖ := by
      simpa only [EuclideanSpace.basisFun_inner,Real.norm_eq_abs] using
        (abs_real_inner_le_norm (EuclideanSpace.basisFun ι ℝ k) (U x)).trans_eq (by simp)
    apply hRad.mono ((hUc i).mul (hUc j)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖U x i*U x j‖ ≤ ‖‖U x‖^2‖
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),pow_two]
      exact mul_le_mul (hcoord x i) (hcoord x j) (norm_nonneg _) (norm_nonneg _)
  have hsecond (i j : ι) : Integrable (fun x => ‖ρ x‖ * (U x i*U x j)) μ :=
    hρLp.norm.integrable_mul (hpair i j)
  have hr := complexFrobeniusNorm_centered_le ρ U hρ hUc hsecond
    (hρLp.integrable (by norm_num)) hfirst hn
  have hF := centeredLikelihood_absolute_frobenius prior s z v hp hE hBd hSmall
  have hmean := complexWeightedMean_sq_le_centered_perturbation U ρ hU hU2
    (Channel.integral_posteriorFluctuation prior s z) hρLp
  rw [← channelCovarianceMatrix_eq_secondMomentMatrix prior s z] at hmean
  have hm := hmean.trans (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _))
  exact hr.trans ((add_le_add hF hm).trans_eq (by ring))

end SqrtDiffusion.Predictor.NovemberCausal
