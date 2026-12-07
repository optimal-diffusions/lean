import SqrtDiffusion.Predictor.NovemberPriorAnalytic

/-! Spatial differentiation of the actual complex posterior at fixed time. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def channelRawMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (q : EulerTiltParameter ι) : ℂ :=
  ∫ x, Complex.exp (channelComplexTiltExponent prior s z q x) * V x
    ∂Channel.posterior prior s z

/-- Actual directional derivative of the unnormalized physical moment.
It inserts the genuine sufficient statistic and does not differentiate an
assumed posterior identity. -/
theorem hasDerivAt_channelRawMoment_spatial (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖ ≤ C*(1+‖Channel.posteriorFluctuation prior s z x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re)
    (d : EuclideanSpace ℂ ι) :
    let L := fun x => complexBilinearRealDot d (Channel.posteriorFluctuation prior s z x)
    HasDerivAt (fun w : ℂ => channelRawMoment prior s z V (p.1,p.2+w•d))
      (Complex.exp p.1 * channelRawMoment prior s z (fun x => L x * V x) p) 0 := by
  let r := z - Channel.posteriorMean prior s z
  let U := Channel.posteriorFluctuation prior s z
  let k := ((Real.exp (-‖r‖^2/2) / Channel.normalizer prior s z : ℝ) : ℂ)
  let b := channelPriorCoefficients r p
  let e : EulerTiltParameter ι := (0,Complex.exp p.1 • d)
  let L := fun x => complexBilinearRealDot d (U x)
  let G := fun q => ∫ x, Complex.exp (priorGaussianForm (U x) q) • V x ∂prior
  let G' := fun x => (Complex.exp (priorGaussianForm (U x) b) • priorGaussianForm (U x)).smulRight (V x)
  have hb : 0 < b.1.re := by
    change 0 < (((Complex.exp p.1)^2)/2).re
    rw [show (2:ℂ) = (↑(2:ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    positivity
  obtain ⟨_, hGi, hG⟩ := hasFDerivAt_priorGaussianIntegral
    (measurable_channelComplexTilt_signal prior s z) hV hC hGrowth hb
  have hcurve : HasDerivAt (fun w : ℂ => b + w • e) e 0 := (by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0:ℂ)).smul_const e).const_add b))
  have hh : HasDerivAt (fun w : ℂ => G (b+w•e)) ((∫ x, G' x ∂prior) e) 0 := by
    have h₀ : HasFDerivAt G (∫ x, G' x ∂prior) ((fun w : ℂ => b + w•e) 0) := by
      simp only [zero_smul, add_zero]
      exact hG
    exact h₀.comp_hasDerivAt 0 hcurve
  have hfun : (fun w : ℂ => channelRawMoment prior s z V (p.1,p.2+w•d)) =
      fun w => k*G (b+w•e) := by
    funext w
    unfold channelRawMoment
    rw [channelComplexMoment_eq_prior]
    have he : channelPriorCoefficients r (p.1,p.2+w•d) = b+w•e := by
      apply Prod.ext
      · simp [b, e, channelPriorCoefficients]
      · change Complex.exp p.1 • (realEuclideanComplexification r + (p.2 + w • d)) =
          Complex.exp p.1 • (realEuclideanComplexification r + p.2) + w • (Complex.exp p.1 • d)
        rw [← add_assoc, smul_add, smul_comm (Complex.exp p.1) w]
    dsimp only [G, k, smul_eq_mul]
    rw [he]
  rw [hfun]
  convert hh.const_mul k using 1
  change Complex.exp p.1 * channelRawMoment prior s z (fun x => L x * V x) p =
    k * (∫ x, G' x ∂prior) e
  rw [ContinuousLinearMap.integral_apply hGi e, channelRawMoment, channelComplexMoment_eq_prior]
  dsimp only
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp p.1 * (Complex.exp (priorGaussianForm (U x) b) * (L x * V x)) =
    Complex.exp (priorGaussianForm (U x) b) * ((priorGaussianForm (U x)) e) * V x
  rw [priorGaussianForm_apply (U x) e]
  change _ = Complex.exp (priorGaussianForm (U x) b) *
    (complexBilinearRealDot (Complex.exp p.1 • d) (U x) - 0 * (‖U x‖^2 : ℝ)) * V x
  rw [complexBilinearRealDot_smul, zero_mul, sub_zero]
  change Complex.exp p.1 * (Complex.exp (priorGaussianForm (U x) b) *
    (complexBilinearRealDot d (U x) * V x)) = _
  ring


def channelNormalizedMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (q : EulerTiltParameter ι) : ℂ :=
  ∫ x, channelComplexTiltDensity prior s z q x * V x ∂Channel.posterior prior s z

theorem channelNormalizedMoment_eq_div (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (q : EulerTiltParameter ι) :
    channelNormalizedMoment prior s z V q =
      channelRawMoment prior s z V q / channelComplexTiltPartition prior s z q := by
  unfold channelNormalizedMoment channelRawMoment
  rw [div_eq_inv_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold channelComplexTiltDensity normalizedDensity partition channelComplexTiltPartition
  ring

theorem channelRawMoment_one_eq (s : ℝ) (z : EuclideanSpace ℝ ι) (q : EulerTiltParameter ι) :
    channelRawMoment prior s z (fun _ => 1) q = channelComplexTiltPartition prior s z q := by
  simp only [channelRawMoment, mul_one, channelComplexTiltPartition]

/-- Differentiation inserts the actual centered sufficient statistic in the
normalized moment, with the correct product of normalized first moments. -/
theorem hasDerivAt_channelNormalizedMoment_spatial (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖ ≤ C*(1+‖Channel.posteriorFluctuation prior s z x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0)
    (d : EuclideanSpace ℂ ι) :
    let L := fun x => complexBilinearRealDot d (Channel.posteriorFluctuation prior s z x)
    HasDerivAt (fun w : ℂ => channelNormalizedMoment prior s z V (p.1,p.2+w•d))
      (Complex.exp p.1 * (channelNormalizedMoment prior s z (fun x => L x * V x) p -
        channelNormalizedMoment prior s z L p * channelNormalizedMoment prior s z V p)) 0 := by
  let L := fun x => complexBilinearRealDot d (Channel.posteriorFluctuation prior s z x)
  have hN := hasDerivAt_channelRawMoment_spatial prior s z hV hC hGrowth hp d
  have hZ' := hasDerivAt_channelRawMoment_spatial prior s z (V := fun _ => (1:ℂ))
    aestronglyMeasurable_const (C := 1) (by norm_num)
    (Filter.Eventually.of_forall fun x => by simp) hp d
  dsimp only at hN hZ' ⊢
  simp only [channelRawMoment_one_eq, mul_one] at hZ'
  have h := hN.fun_div hZ' (by simpa only [zero_smul, add_zero] using hZ)
  simp only [zero_smul, add_zero] at h
  simp_rw [channelNormalizedMoment_eq_div]
  convert h using 1
  field_simp [hZ]

end SqrtDiffusion.Posterior

namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- An actual coordinate derivative of the physical field on a retained
posterior, including the second factor of the physical time scaling. -/
theorem hasDerivAt_centeredVelocity_basis (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0 < ((Complex.exp v.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z v ≠ 0)
    (hρ : MemLp (channelComplexTiltDensity prior s z v) 2 (Channel.posterior prior s z))
    (i j : ι) :
    let d := EuclideanSpace.basisFun ι ℂ j
    let U := Channel.posteriorFluctuation prior s z
    let ρ := channelComplexTiltDensity prior s z v
    HasDerivAt (fun w : ℂ => centeredVelocity prior s z (v.1,v.2+w•d) i)
      ((Complex.exp v.1)^2 * complexCenteredSecondMoment (Channel.posterior prior s z) ρ U i j) 0 := by
  classical
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let ρ := channelComplexTiltDensity prior s z v
  let d := EuclideanSpace.basisFun ι ℂ j
  have hU : Measurable U := measurable_channelComplexTilt_signal prior s z
  have hUc (k : ι) : Measurable (fun x => U x k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable).comp hU
  have hU2 : MemLp U 2 μ := Channel.memLp_posteriorFluctuation prior s z 2
  have hU4 := Channel.memLp_posteriorFluctuation prior s z 4
  have hcoord (x : EuclideanSpace ℝ ι) (k : ι) : ‖U x k‖ ≤ ‖U x‖ := PiLp.norm_apply_le _ _
  have hUi (k : ι) : MemLp (fun x => U x k) 2 μ := by
    simpa only [EuclideanSpace.basisFun_inner] using
      hU2.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ k)
  have hfirst (k : ι) : Integrable (fun x => ρ x*(U x k:ℂ)) μ :=
    hρ.integrable_mul (Complex.ofRealCLM.comp_memLp' (hUi k))
  have hRad : MemLp (fun x => ‖U x‖^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hU.norm.pow_const 2).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using hU4.integrable_norm_pow')
  have hpair (i j : ι) : MemLp (fun x => U x i*U x j) 2 μ := by
    apply hRad.mono ((hUc i).mul (hUc j)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖U x i*U x j‖ ≤ ‖‖U x‖^2‖
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),pow_two]
      exact mul_le_mul (hcoord x i) (hcoord x j) (norm_nonneg _) (norm_nonneg _)
  have hsecond (i j : ι) : Integrable (fun x => ρ x*((U x i*U x j:ℝ):ℂ)) μ :=
    hρ.integrable_mul (Complex.ofRealCLM.comp_memLp' (hpair i j))
  have hn : (∫ x, ρ x ∂μ)=1 := integral_normalizedDensity hZ
  have hcov := complexCenteredSecondMoment_eq_sub_rank_one ρ U
    (hρ.integrable (by norm_num)) hfirst hsecond hn i j
  have hgrowth : ∀ᵐ x ∂prior, ‖(U x i : ℂ)‖ ≤ 1*(1+‖U x‖^2) := by
    filter_upwards with x
    rw [Complex.norm_real, one_mul]
    exact (hcoord x i).trans (by nlinarith [sq_nonneg (‖U x‖-1)])
  have hh := hasDerivAt_channelNormalizedMoment_spatial prior s z
    (hUc i).complex_ofReal.aestronglyMeasurable (by norm_num) hgrowth hv hZ d
  have hdot (x : EuclideanSpace ℝ ι) : complexBilinearRealDot d (U x) = (U x j : ℂ) := by
    simp [d, complexBilinearRealDot, EuclideanSpace.basisFun_apply,
      Finset.sum_ite_eq']
  change HasDerivAt (fun w : ℂ => channelNormalizedMoment prior s z
      (fun x => (U x i : ℂ)) (v.1,v.2+w•d))
    (Complex.exp v.1 * (channelNormalizedMoment prior s z
        (fun x => complexBilinearRealDot d (U x) * (U x i:ℂ)) v -
      channelNormalizedMoment prior s z (fun x => complexBilinearRealDot d (U x)) v *
        channelNormalizedMoment prior s z (fun x => (U x i:ℂ)) v)) 0 at hh
  simp_rw [hdot] at hh
  have hzMean (k : ι) : channelNormalizedMoment prior s z (fun x => (U x k : ℂ)) v =
      complexWeightedMean μ ρ U k := rfl
  have hzSecond : channelNormalizedMoment prior s z (fun x => (U x j : ℂ)*(U x i : ℂ)) v =
      complexSecondMoment μ ρ U i j := by
    unfold channelNormalizedMoment complexSecondMoment
    simp only [Complex.ofReal_mul]
    congr 1
    funext x
    ring
  rw [hzMean,hzMean,hzSecond, mul_comm (complexWeightedMean μ ρ U j), ← hcov] at hh
  dsimp only
  have h := hh.const_mul (Complex.exp v.1)
  have hfun :
      (fun w : ℂ => centeredVelocity prior s z (v.1,v.2+w•d) i) =
      fun w => Complex.exp v.1 * channelNormalizedMoment prior s z
        (fun x => (U x i : ℂ)) (v.1,v.2+w•d) := by
    funext w
    simp only [centeredVelocity, PiLp.smul_apply, smul_eq_mul, complexWeightedMean,
      channelNormalizedMoment, U]
  change HasDerivAt (fun w : ℂ => centeredVelocity prior s z (v.1,v.2+w•d) i)
    ((Complex.exp v.1)^2 * complexCenteredSecondMoment μ ρ U i j) 0
  rw [hfun]
  simpa only [pow_two, mul_assoc] using h


def centeredVelocitySpatialMatrix (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) (i j : ι) : ℂ :=
  deriv (fun w : ℂ => centeredVelocity prior s z
    (v.1,v.2+w•EuclideanSpace.basisFun ι ℂ j) i) 0

/-- The full spatial Jacobian has exactly the physical covariance Frobenius
scale. Taking absolute values after integration does not introduce a dimension loss. -/
theorem centeredVelocitySpatialMatrix_frobenius (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0 < ((Complex.exp v.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z v ≠ 0)
    (hρ : MemLp (channelComplexTiltDensity prior s z v) 2 (Channel.posterior prior s z)) :
    complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z v) =
      (Real.exp v.1.re)^2 *
        complexFrobeniusNorm (complexCenteredSecondMoment (Channel.posterior prior s z)
          (channelComplexTiltDensity prior s z v) (Channel.posteriorFluctuation prior s z)) := by
  let M := complexCenteredSecondMoment (Channel.posterior prior s z)
    (channelComplexTiltDensity prior s z v) (Channel.posteriorFluctuation prior s z)
  have hM (i j : ι) : centeredVelocitySpatialMatrix prior s z v i j =
      (Complex.exp v.1)^2 * M i j :=
    (hasDerivAt_centeredVelocity_basis prior s z hv hZ hρ i j).deriv
  have hflat : complexMatrixEuclidean (centeredVelocitySpatialMatrix prior s z v) =
      (Complex.exp v.1)^2 • complexMatrixEuclidean M := by
    apply PiLp.ext
    intro k
    exact hM k.1 k.2
  rw [complexFrobeniusNorm_eq_euclideanNorm, hflat, norm_smul, norm_pow, Complex.norm_exp,
    complexFrobeniusNorm_eq_euclideanNorm]

theorem centeredLikelihood_spatial_jacobian_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) (hv : 0 < ((Complex.exp v.1)^2).re)
    {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z v) ≤
      (Real.exp v.1.re)^2 *
        ((Real.exp 1 + 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))) *
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
        Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
            ∂Channel.posterior prior s z) *
          Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))) := by
  have hρ := centeredLikelihood_density_memLp_two prior s z v hp hE hBd hSmall
  have hnorm := (centeredLikelihood_normalizer prior s z v hp hE hBd hSmall).1
  have hZ : channelComplexTiltPartition prior s z v ≠ 0 := by
    intro hz
    rw [centeredLikelihood_partition, hz, mul_zero, norm_zero] at hnorm
    norm_num at hnorm
  rw [centeredVelocitySpatialMatrix_frobenius prior s z hv hZ hρ]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact centeredLikelihood_complex_covariance prior s z v hp hE hBd hSmall


/-- From the Euclidean coordinate matrix to the operator norm, without
a dimension-dependent norm equivalence. -/
theorem complexOpNorm_le_frobenius (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    ‖A‖ ≤ complexFrobeniusNorm (fun i j => A (EuclideanSpace.basisFun ι ℂ j) i) := by
  let M := fun i j : ι => A (EuclideanSpace.basisFun ι ℂ j) i
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have he (i : ι) : A x i = ∑ j, x j * M i j := by
    let B := (EuclideanSpace.proj (𝕜 := ℂ) i).comp A
    have hy := congrArg B ((EuclideanSpace.basisFun ι ℂ).sum_repr x)
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr] at hy
    exact hy.symm
  have hb (i : ι) : ‖A x i‖^2 ≤ (∑ j, ‖M i j‖^2)*‖x‖^2 := by
    rw [he]
    have ht := norm_sum_le Finset.univ (fun j => x j*M i j)
    simp only [norm_mul] at ht
    have h := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖x j‖) (fun j => ‖M i j‖))
    rw [EuclideanSpace.norm_sq_eq]
    exact h.trans_eq (mul_comm _ _)
  change ‖A x‖ ≤ complexFrobeniusNorm M * ‖x‖
  have hsq : ‖A x‖^2 ≤ (complexFrobeniusNorm M*‖x‖)^2 := by
    rw [mul_pow, complexFrobeniusNorm, complexFrobeniusSq, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hb i
  have hn : 0 ≤ complexFrobeniusNorm M * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  by_contra! h
  have hs := mul_self_lt_mul_self hn h
  nlinarith only [hs, hsq]

/-- The actual complex displacement derivative has operator norm at most
the actual Jacobian Frobenius norm. -/
theorem norm_fderiv_centeredVelocity_spatial_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0 < ((Complex.exp v.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z v ≠ 0) :
    ‖fderiv ℂ (fun Δ => centeredVelocity prior s z (v.1,Δ)) v.2‖ ≤
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z v) := by
  let F := fun Δ => centeredVelocity prior s z (v.1,Δ)
  have hi : DifferentiableAt ℂ (fun Δ : EuclideanSpace ℂ ι => (v.1, Δ)) v.2 :=
    (differentiableAt_const v.1).prodMk differentiableAt_id
  have hd : DifferentiableAt ℂ F v.2 := by
    have ho : DifferentiableAt ℂ (centeredVelocity prior s z) ((fun Δ : EuclideanSpace ℂ ι => (v.1, Δ)) v.2) :=
      differentiableAt_centeredVelocity prior s z hv hZ
    exact ho.comp v.2 hi
  let A := fderiv ℂ F v.2
  have hm (i j : ι) : centeredVelocitySpatialMatrix prior s z v i j =
      A (EuclideanSpace.basisFun ι ℂ j) i := by
    let d := EuclideanSpace.basisFun ι ℂ j
    have hcurve : HasDerivAt (fun w : ℂ => v.2+w•d) d 0 := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const d).const_add v.2)
    have hF : HasFDerivAt F A ((fun w : ℂ => v.2+w•d) 0) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp := hF.comp_hasDerivAt 0 hcurve
    have hproj := (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp
    exact hproj.deriv
  rw [show centeredVelocitySpatialMatrix prior s z v = _ from funext fun i => funext (hm i)]
  exact complexOpNorm_le_frobenius A

/-- Integrating the actual displacement Jacobian over a convex retained
slice gives the secant estimate needed in the Picard contraction. -/
theorem centeredVelocity_spatial_secant (s t : ℝ) (τ : ℂ) (z : EuclideanSpace ℝ ι)
    (S : Set (EuclideanSpace ℂ ι)) (hS : Convex ℝ S)
    (hτ : 0 < ((Complex.exp τ)^2).re)
    (hZ : ∀ x ∈ S, channelComplexTiltPartition prior s z (τ,x) ≠ 0)
    (hM : ∀ x ∈ S, complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (τ,x)) ≤ t)
    {x y : EuclideanSpace ℂ ι} (hx : x ∈ S) (hy : y ∈ S) :
    ‖centeredVelocity prior s z (τ,y) - centeredVelocity prior s z (τ,x)‖ ≤ t*‖y-x‖ := by
  apply hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) _ _ hx hy
  · intro a ha
    have hi : DifferentiableAt ℂ (fun Δ : EuclideanSpace ℂ ι => (τ, Δ)) a :=
      (differentiableAt_const τ).prodMk differentiableAt_id
    have ho : DifferentiableAt ℂ (centeredVelocity prior s z) ((fun Δ : EuclideanSpace ℂ ι => (τ, Δ)) a) :=
      differentiableAt_centeredVelocity prior s z hτ (hZ a ha)
    exact ho.comp a hi
  · exact fun a ha => (norm_fderiv_centeredVelocity_spatial_le prior s z hτ (hZ a ha)).trans (hM a ha)

end SqrtDiffusion.Predictor.NovemberCausal
