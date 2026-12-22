import SqrtDiffusion.Probability.NovemberPositiveMixturePower
import SqrtDiffusion.Posterior.GaussianUnboundedReplica

/-! The positive squared-inner-product replica for the actual anchored
Gaussian matrix numerator. Both the Gaussian exponent and the radial
cutoff retain the Hilbert--Schmidt, not the trace, scale. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual anchored likelihood, with Gaussian precision `t^2`. -/
def anchoredCovarianceWeight (t : ℝ) (β g u : E) : ℝ :=
  gaussianExponential t (t • β + g) u

theorem anchoredCovarianceWeight_exp (t : ℝ) (β g u : E) :
    anchoredCovarianceWeight t β g u =
    Real.exp (t * ⟪u,g⟫ - t^2 * ‖u‖^2 / 2 + t^2 * ⟪β,u⟫) := by
  unfold anchoredCovarianceWeight gaussianExponential
  simp only [inner_add_right, real_inner_smul_right, real_inner_comm u β]
  congr 1
  ring

/-- Unnormalized second moment of the old centered signal at the new
Gaussian observation. -/
def anchoredCovarianceRaw (μ : Measure Ω) (t : ℝ) (β : E) (U : Ω → E) (g : E) :
    ι → ι → ℝ :=
  realWeightedSecondMoment μ (fun x => anchoredCovarianceWeight t β g (U x)) U

/-- The part of the replica weight which does not depend on the Gaussian. -/
def covarianceReplicaEnvelope (t q : ℝ) (β u v : E) : ℝ :=
  Real.exp (t^2 * ⟪β,u+v⟫ - t^2 * (‖u‖^2+‖v‖^2)/2 + q*t^2*‖u+v‖^2/2)

/-- The q-th power of this section is an exact Gaussian likelihood. -/
def covarianceReplicaSection (t q : ℝ) (u v g : E) : ℝ :=
  Real.exp (t * ⟪u+v,g⟫ - q*t^2*‖u+v‖^2/2)

theorem anchoredCovarianceWeight_mul (t q : ℝ) (β g u v : E) :
    anchoredCovarianceWeight t β g u * anchoredCovarianceWeight t β g v =
    covarianceReplicaEnvelope t q β u v * covarianceReplicaSection t q u v g := by
  rw [anchoredCovarianceWeight_exp, anchoredCovarianceWeight_exp]
  unfold covarianceReplicaEnvelope covarianceReplicaSection
  simp only [← Real.exp_add, inner_add_left, inner_add_right]
  congr 1
  ring

theorem lintegral_covarianceReplicaSection_rpow (t q : ℝ) (u v : E) :
    (∫⁻ g, ENNReal.ofReal (covarianceReplicaSection t q u v g) ^ q ∂stdGaussian E) = 1 := by
  have he (g : E) : ENNReal.ofReal (covarianceReplicaSection t q u v g) ^ q =
      ENNReal.ofReal (gaussianExponential (t*q) g (u+v)) := by
    unfold covarianceReplicaSection gaussianExponential
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianExponential (t*q) (u+v))
    (.of_forall fun g => (Real.exp_pos _).le), integral_gaussianExponential]
  simp

theorem covarianceReplicaEnvelope_le (t q : ℝ) (hq : 0 ≤ q) (β u v : E) :
    covarianceReplicaEnvelope t q β u v ≤
      Real.exp (t^2*‖β‖^2) * (Real.exp (q*t^2*‖u‖^2) * Real.exp (q*t^2*‖v‖^2)) := by
  unfold covarianceReplicaEnvelope
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hβ : ⟪β,u+v⟫ ≤ (‖u‖^2+‖v‖^2)/2+‖β‖^2 := by
    rw [inner_add_right]
    nlinarith only [(le_abs_self ⟪β,u⟫).trans (abs_real_inner_le_norm β u),
      (le_abs_self ⟪β,v⟫).trans (abs_real_inner_le_norm β v),
      sq_nonneg (‖β‖-‖u‖), sq_nonneg (‖β‖-‖v‖)]
  have huv : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
    rw [norm_add_sq_real]
    nlinarith only [(le_abs_self ⟪u,v⟫).trans (abs_real_inner_le_norm u v),
      sq_nonneg (‖u‖-‖v‖)]
  have hA := mul_le_mul_of_nonneg_left hβ (sq_nonneg t)
  have hB := mul_le_mul_of_nonneg_left huv (show 0 ≤ q*t^2/2 by positivity)
  nlinarith only [hA,hB]

/-- The unbounded actual raw-matrix high moment. Its 2q-Frobenius moment
is bounded by the q-th power of the explicitly radially tilted replica. -/
theorem lintegral_anchoredCovarianceRaw_frobeniusSq_rpow_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t q c K R : ℝ) (hq : 1 < q) (hc : 0 < c) (hR : 0 ≤ R)
    (hcoef : 2*t^2*q ≤ c/2) (hsmall : 2*t^2*q*R^2 ≤ 1) (hcut : 8*K/c ≤ R^2)
    (β : E) (U : Ω → E) (hU : Measurable U)
    (hExp : Integrable (fun x => Real.exp (c * ‖U x‖^2)) μ)
    (hK : (∫ x, Real.exp (c * ‖U x‖^2) ∂μ) ≤ Real.exp K) :
    (∫⁻ g, (ENNReal.ofReal (frobeniusSq (anchoredCovarianceRaw μ t β U g))) ^ q ∂stdGaussian E) ≤
    (ENNReal.ofReal (Real.exp (t^2*‖β‖^2) *
      (2*Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4/c)*Real.exp (-c*R^2/8))^2)) ^ q := by
  let ρ := μ.prod μ
  let w : Ω × Ω → ℝ≥0∞ := fun x => ENNReal.ofReal
    ((⟪U x.1,U x.2⟫)^2 * covarianceReplicaEnvelope t q β (U x.1) (U x.2))
  let f : (Ω × Ω) × E → ℝ≥0∞ := fun p => ENNReal.ofReal
    (covarianceReplicaSection t q (U p.1.1) (U p.1.2) p.2)
  have hw : Measurable w := by unfold w covarianceReplicaEnvelope; fun_prop
  have hf : Measurable f := by unfold f covarianceReplicaSection; fun_prop
  have hmix := SqrtDiffusion.Probability.November.lintegral_rpow_positive_mixture_le
    ρ (stdGaussian E) hq hw hf (fun x => (lintegral_covarianceReplicaSection_rpow
      t q (U x.1) (U x.2)).le)
  have hi0 : Integrable (fun x => ‖U x‖^2) μ := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,Real.exp_zero,one_mul]
      using integrable_gaussianWeighted_norm_sq (μ := μ) 0 c hc (by nlinarith) U hU hExp
  have hrep (g : E) :
      ENNReal.ofReal (frobeniusSq (anchoredCovarianceRaw μ t β U g)) =
        ∫⁻ x, w x * f (x,g) ∂ρ := by
    let r := fun x => anchoredCovarianceWeight t β g (U x)
    have hr : Measurable r := by unfold r anchoredCovarianceWeight gaussianExponential; fun_prop
    have hr0 (x : Ω) : 0 ≤ r x := Real.exp_nonneg _
    have hi : Integrable (fun x => r x * ‖U x‖^2) μ := by
      refine (hi0.const_mul (Real.exp (‖t • β+g‖^2/2))).mono' (hr.mul (hU.norm.pow_const 2)).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hr0 x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self (r x)).trans (norm_gaussianExponential_le_exp_norm_sq t (t • β+g) (U x))) (sq_nonneg _)
    obtain ⟨hri,hre⟩ := integral_prod_weighted_inner_sq_eq_frobenius r U hr hU hr0 hi
    change ENNReal.ofReal (frobeniusSq (realWeightedSecondMoment μ r U)) = _
    rw [← hre, ofReal_integral_eq_lintegral_ofReal hri
      (.of_forall fun x => mul_nonneg (mul_nonneg (hr0 x.1) (hr0 x.2)) (sq_nonneg _))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (r x.1 * r x.2 * ⟪U x.1,U x.2⟫^2) =
      ENNReal.ofReal (⟪U x.1,U x.2⟫^2 * covarianceReplicaEnvelope t q β (U x.1) (U x.2)) *
        ENNReal.ofReal (covarianceReplicaSection t q (U x.1) (U x.2) g)
    have hEnv0 : 0 ≤ covarianceReplicaEnvelope t q β (U x.1) (U x.2) := Real.exp_nonneg _
    rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hEnv0)]
    apply congrArg ENNReal.ofReal
    dsimp only [r]
    rw [anchoredCovarianceWeight_mul]
    ring
  simp_rw [← hrep] at hmix
  refine hmix.trans (ENNReal.rpow_le_rpow ?_ (by linarith))
  let a := Real.sqrt (2*t^2*q)
  have hq0 : 0 ≤ q := by linarith
  have ha : a^2 = 2*t^2*q := Real.sq_sqrt
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) hq0)
  let Rw := fun x => Real.exp (a^2*‖U x‖^2/2)
  let C := Real.exp (t^2*‖β‖^2)
  let B := 2*Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
         (4/c)*Real.exp (-c*R^2/8)
  have hiW := integrable_gaussianWeighted_norm_sq (μ := μ) a c hc (by rwa [ha]) U hU hExp
  obtain ⟨hiR,hRW⟩ := integral_prod_weighted_inner_sq_eq_frobenius (μ := μ)
    Rw U (by dsimp [Rw]; fun_prop) hU (fun _ => Real.exp_nonneg _) hiW
  have hCap := sqrt_frobeniusSq_gaussianWeightedSecondMoment_le_cutoff (μ := μ)
    a c K R hc (by rwa [ha]) hR (by rwa [ha]) hcut U hU hExp hK
  have hFB : frobeniusSq (realWeightedSecondMoment μ Rw U) ≤ B^2 := by
    rw [← Real.sq_sqrt (show 0 ≤ frobeniusSq (realWeightedSecondMoment μ Rw U) by
      unfold frobeniusSq; positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hCap 2
  change (∫⁻ x,w x ∂ρ) ≤ ENNReal.ofReal (C*B^2)
  calc
    _ ≤ ∫⁻ x : Ω × Ω, ENNReal.ofReal (C*(Rw x.1*Rw x.2*⟪U x.1,U x.2⟫^2)) ∂ρ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      have h := covarianceReplicaEnvelope_le t q (by linarith) β (U x.1) (U x.2)
      have he (y : Ω) : Rw y = Real.exp (q*t^2*‖U y‖^2) := by
        dsimp [Rw]
        rw [ha]
        congr 1
        ring
      rw [← he x.1, ← he x.2] at h
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
    _ = ENNReal.ofReal (C*frobeniusSq (realWeightedSecondMoment μ Rw U)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hiR.const_mul C)
        (.of_forall fun _ => by dsimp [C,Rw]; positivity), integral_const_mul, hRW]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hFB (Real.exp_nonneg _))


/-- A direct dimension-free centering inequality: the cross term in the
Frobenius square is one nonnegative centered scalar second moment. -/
theorem frobeniusSq_realCenteredSecondMoment_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → E) (hU : MemLp U 2 μ) :
    frobeniusSq (realCenteredSecondMoment μ U) ≤ frobeniusSq (secondMomentMatrix (μ := μ) U) := by
  classical
  let m := realCoordinateMean μ U
  let V := fun x => U x-m
  let S := realCenteredSecondMoment μ U
  have hprod (Y : Ω → E) (hY : MemLp Y 2 μ) (i j : ι) :
      Integrable (fun x => Y x i * Y x j) μ := by
    have hi := hY.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
    have hj := hY.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ j)
    exact (hi.integrable_mul hj).congr (.of_forall fun x => by
      change ⟪EuclideanSpace.basisFun ι ℝ i,Y x⟫ * ⟪EuclideanSpace.basisFun ι ℝ j,Y x⟫ =
        Y x i * Y x j
      simp only [EuclideanSpace.basisFun_inner])
  have hcoord (i : ι) : Integrable (fun x => U x i) μ := by
    have h := (hU.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)).integrable (by norm_num)
    simpa only [EuclideanSpace.basisFun_inner] using h
  have hV : MemLp V 2 μ := hU.sub (memLp_const m)
  have hV₂ (i j : ι) : Integrable (fun x => (1:ℝ)*(V x i*V x j)) μ := by
    simpa only [one_mul] using hprod V hV i j
  have heS : realWeightedSecondMoment μ (fun _ => 1) V = S := by
    funext i j
    simp only [realWeightedSecondMoment,one_mul,S,realCenteredSecondMoment,secondMomentMatrix,V,m]
  have hCross : 0 ≤ ∑ i, ∑ j, (m i*m j)*S i j := by
    have hp : 0 ≤ ∫ x, (1:ℝ)*⟪m,V x⟫^2 ∂μ := integral_nonneg fun _ => by positivity
    rw [integral_weighted_projection_sq (fun _ => 1) V m hV₂,heS] at hp
    exact hp
  have hRaw : secondMomentMatrix (μ := μ) U = fun i j => S i j+m i*m j := by
    funext i j
    dsimp only [S,m]
    rw [realCenteredSecondMoment_eq_sub_rank_one U hcoord (hprod U hU)]
    ring
  rw [hRaw]
  have hx (i j : ι) :
      (S i j+m i*m j)^2 = S i j^2+2*((m i*m j)*S i j)+(m i*m j)^2 := by ring
  unfold frobeniusSq
  simp_rw [hx,Finset.sum_add_distrib,← Finset.mul_sum]
  have hn : 0 ≤ ∑ i, ∑ j, (m i*m j)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hCross,hn]


/-- The actual anchored partition, all sections finite by square completion. -/
def anchoredCovariancePartition (μ : Measure Ω) (t : ℝ) (β : E) (U : Ω → E) (g : E) : ℝ :=
  ∫ x, anchoredCovarianceWeight t β g (U x) ∂μ

theorem anchoredCovariancePartition_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : ℝ) (β : E) (U : Ω → E) (hU : Measurable U)
    (hi2 : Integrable (fun x => ‖U x‖^2) μ) (hcenter : (∫ x,U x ∂μ)=0)
    (hsmall : t^2*(∫ x,‖U x‖^2 ∂μ) ≤ 1) (g : E) :
    1/2 ≤ anchoredCovariancePartition μ t β U g := by
  let v := t • β+g
  let φ := fun x => t*⟪v,U x⟫-t^2*‖U x‖^2/2
  have hL : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hi2
  have hiU := hL.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hiφ : Integrable φ μ := ((hiU.const_inner v).const_mul t).sub
    ((hi2.const_mul (t^2)).div_const 2)
  have he (x : Ω) : Real.exp (φ x) = anchoredCovarianceWeight t β g (U x) := by
    unfold φ anchoredCovarianceWeight gaussianExponential
    rw [real_inner_comm v (U x)]
  have hiE : Integrable (fun x => Real.exp (φ x)) μ := by
    refine (integrable_const (Real.exp (‖v‖^2/2))).mono' (by dsimp [φ]; fun_prop)
      (.of_forall fun x => ?_)
    rw [he]
    exact norm_gaussianExponential_le_exp_norm_sq t v (U x)
  have hM : (∫ x,φ x ∂μ) = -t^2*(∫ x,‖U x‖^2 ∂μ)/2 := by
    unfold φ
    rw [integral_sub (f := fun x => t*⟪v,U x⟫) (g := fun x => t^2*‖U x‖^2/2)
      ((hiU.const_inner v).const_mul t) ((hi2.const_mul (t^2)).div_const 2),
      integral_const_mul,integral_div,integral_const_mul,integral_inner hiU v,hcenter,inner_zero_right]
    ring
  have hJ := exp_integral_le_integral_exp_real φ hiφ hiE
  rw [hM] at hJ
  simp_rw [he] at hJ
  have hExp : Real.exp (t^2*(∫ x,‖U x‖^2 ∂μ)/2) ≤ 2 := exp_le_two_of_le_half _ (by linarith)
  have hHalf : (1/2:ℝ) ≤ Real.exp (-t^2*(∫ x,‖U x‖^2 ∂μ)/2) := by
    rw [show -t^2*(∫ x,‖U x‖^2 ∂μ)/2 = -(t^2*(∫ x,‖U x‖^2 ∂μ)/2) by ring,
      Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith
  exact hHalf.trans hJ

end SqrtDiffusion.Posterior
