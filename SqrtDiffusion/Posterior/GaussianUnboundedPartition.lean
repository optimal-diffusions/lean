import SqrtDiffusion.Posterior.GaussianUnboundedLinearMehler

/-! The actual centered Gaussian partition perturbation at covariance scale.
This is the scalar part of the independently reviewed normalized-vector
tranche. No normalizer or remainder bound is supplied as a premise. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Absolute Fubini integrability for the scalar unbounded remainder replica. -/
theorem integrable_gaussianLinearReplica (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (henv : Integrable (fun ω => Real.exp (t^2*‖U ω‖^2/2)) μ) :
    Integrable (fun z : EuclideanSpace ℝ ι × (Ω × Ω) =>
      gaussianLinearRemainderKernel t z.1 (U z.2.1)*
        gaussianLinearRemainderKernel t z.1 (U z.2.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.prod μ)) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι × (Ω × Ω) =>
      gaussianLinearRemainderKernel t z.1 (U z.2.1)*gaussianLinearRemainderKernel t z.1 (U z.2.2)) := by
    unfold gaussianLinearRemainderKernel gaussianExponential
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun p =>
    integrable_gaussianLinearRemainderKernel_mul t (U p.1) (U p.2), ?_⟩
  refine (henv.mul_prod henv).mono' hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
  filter_upwards [] with p
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using integral_abs_gaussianLinearRemainderKernel_mul_le t (U p.1) (U p.2)

/-- Centering exactly removes the scalar partition's constant and linear
chaoses, before any Gaussian norm is estimated. -/
theorem gaussianPartitionPerturbation_eq_integral_linearRemainder (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) (g : EuclideanSpace ℝ ι) :
    gaussianPartitionPerturbation μ t U g =
      ∫ ω, gaussianLinearRemainderKernel t g (U ω) ∂μ := by
  have hiE := integrable_unbounded_gaussianExponential_section (μ := μ) t g U hU
  have hiL := (hiU.inner_const g).const_mul t
  unfold gaussianPartitionPerturbation gaussianWeightedNumerator gaussianLinearRemainderKernel
  simp only [one_mul]
  rw [integral_sub (f := fun ω => gaussianExponential t g (U ω)-1)
      (g := fun ω => t*⟪U ω,g⟫) (hiE.sub (integrable_const _)) hiL,
    integral_sub (f := fun ω => gaussianExponential t g (U ω)) (g := fun _ => (1 : ℝ))
      hiE (integrable_const _), integral_const_mul]
  have hzero : (∫ ω, ⟪U ω,g⟫ ∂μ) = 0 := by
    calc (∫ ω, ⟪U ω,g⟫ ∂μ) = ∫ ω, ⟪g,U ω⟫ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => (real_inner_comm (U ω) g).symm)
      _ = ⟪g,∫ ω, U ω ∂μ⟫ := integral_inner hiU g
      _ = 0 := by rw [hcenter, inner_zero_right]
  rw [hzero]
  simp

/-- The genuine centered partition has the exact scalar signed replica and
Gaussian L² membership under a single exponential-moment hypothesis. -/
theorem gaussianPartitionPerturbation_unbounded_replica (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {c : ℝ}
    (hc : 0 < c) (ht : t^2 ≤ c/4)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (gaussianPartitionPerturbation μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
    (∫ g, (gaussianPartitionPerturbation μ t U g)^2 ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ p : Ω × Ω, Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫ ∂μ.prod μ := by
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two, zero_mul, Real.exp_zero, mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := 0) (by norm_num) hc hexp
  have hiU := ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hi2).integrable (by norm_num)
  have henv : Integrable (fun ω => Real.exp (t^2*‖U ω‖^2/2)) μ := by
    refine hexp.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖U ω‖]
  have hj := integrable_gaussianLinearReplica t U hU henv
  have heq (g : EuclideanSpace ℝ ι) : (gaussianPartitionPerturbation μ t U g)^2 =
      ∫ p : Ω × Ω, gaussianLinearRemainderKernel t g (U p.1)*
        gaussianLinearRemainderKernel t g (U p.2) ∂μ.prod μ := by
    rw [integral_prod_mul (fun ω => gaussianLinearRemainderKernel t g (U ω))
      (fun ω => gaussianLinearRemainderKernel t g (U ω)),
      gaussianPartitionPerturbation_eq_integral_linearRemainder t U hU hiU hcenter, pow_two]
  refine ⟨?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq
      (measurable_gaussianPartitionPerturbation t U hU).aestronglyMeasurable).mpr
    simpa only [← heq] using hj.integral_prod_left
  · simp_rw [heq]
    rw [integral_integral_swap hj]
    apply integral_congr_ae
    filter_upwards [] with p
    exact integral_gaussianLinearRemainderKernel_mul t (U p.1) (U p.2)

/-- The scalar partition remainder keeps its precision squared and its actual
weighted covariance Frobenius scale, without a cutoff tail. -/
theorem integral_sq_gaussianPartitionPerturbation_unbounded_le (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {c : ℝ}
    (hc : 0 < c) (ht : t^2 ≤ c/4)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    (∫ g, (gaussianPartitionPerturbation μ t U g)^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      t^4*frobeniusSq (realWeightedSecondMoment μ (fun ω => Real.exp (t^2*‖U ω‖^2/2)) U) := by
  let r := fun ω => Real.exp (t^2*‖U ω‖^2/2)
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hi2 : Integrable (fun ω => r ω*‖U ω‖^2) μ := by
    have hi := integrable_norm_rpow_mul_exp_norm_sq U hU
      (p := 2) (a := t^2/2) (by norm_num) (by linarith) hexp
    refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [r]
    rw [Real.rpow_two, show t^2/2*‖U ω‖^2 = t^2*‖U ω‖^2/2 by ring]
    ring
  obtain ⟨hiF, hF⟩ := integral_prod_weighted_inner_sq_eq_frobenius r U hr hU (fun _ => Real.exp_nonneg _) hi2
  have hpoint (p : Ω × Ω) :
      |Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫| ≤
        t^4*(r p.1*r p.2*⟪U p.1,U p.2⟫^2) := by
    have hh := abs_exp_sub_one_sub_id_le_sq_mul_exp (t^2*⟪U p.1,U p.2⟫)
    have ha : |⟪U p.1,U p.2⟫| ≤ (‖U p.1‖^2+‖U p.2‖^2)/2 := by
      nlinarith [abs_real_inner_le_norm (U p.1) (U p.2), sq_nonneg (‖U p.1‖-‖U p.2‖)]
    have hb : Real.exp (t^2*|⟪U p.1,U p.2⟫|) ≤ r p.1*r p.2 := by
      dsimp [r]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t)]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hh
    refine hh.trans ?_
    have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg (t^2*⟪U p.1,U p.2⟫))
    convert hm using 1
    ring
  have hiR : Integrable (fun p : Ω × Ω =>
      Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫) (μ.prod μ) :=
    (hiF.const_mul (t^4)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hpoint p)
  rw [(gaussianPartitionPerturbation_unbounded_replica t U hU hc ht hexp hcenter).2]
  calc _ ≤ ∫ p : Ω × Ω, t^4*(r p.1*r p.2*⟪U p.1,U p.2⟫^2) ∂μ.prod μ :=
      integral_mono hiR (hiF.const_mul _) (fun p => (le_abs_self _).trans (hpoint p))
    _ = _ := by rw [integral_const_mul, hF]

/-- The centered partition perturbation retains its actual covariance scale,
with precision `t²` and no radius loss or fixed-cutoff tail. -/
theorem gaussianPartitionPerturbation_unbounded_scale (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (gaussianPartitionPerturbation μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianPartitionPerturbation μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (weightedSecondMomentGrowthConstant κ)*t^2*L) := by
  have hR2 : 0 < R^2 := by positivity
  have hκR' : 4 ≤ κ*R^2 := by nlinarith [(div_le_iff₀ hκ).mp hκR]
  have ht : t^2 ≤ κ/4 := by nlinarith
  have hmem := (gaussianPartitionPerturbation_unbounded_replica t U hU hκ ht hexp hcenter).1
  have hb := weighted_second_moment_log_bound (fun ω => ‖U ω‖^2) U
    (by fun_prop) hU (fun _ => le_rfl) hκ hK (by linarith : 0 < L)
    (by positivity : 0 ≤ t^2/2) (by linarith : t^2/2 ≤ κ/2) hexp hbudget hinit
  have hlog : max 0 (-Real.log L) = 0 := max_eq_left (by linarith [Real.log_nonneg hL])
  rw [hlog, add_zero] at hb
  have hC : 0 ≤ weightedSecondMomentGrowthConstant κ := by
    unfold weightedSecondMomentGrowthConstant
    have hlog' := Real.log_nonneg (le_max_left (1 : ℝ) (2/κ))
    positivity
  have hsmall : (t^2/2)*(K+1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hKR (sq_nonneg t)]
  have he : weightedSecondMomentGrowthConstant κ*(t^2/2)*(K+1) ≤ weightedSecondMomentGrowthConstant κ := by
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hsmall hC
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by linarith : 0 ≤ L))
  have hweight : (fun ω => Real.exp ((t^2/2)*‖U ω‖^2)) =
      (fun ω => Real.exp (t^2*‖U ω‖^2/2)) := by funext ω; congr 1; ring
  rw [hweight] at hb'
  refine ⟨hmem, ?_⟩
  apply eLpNorm_two_le_of_integral_sq_le_real _ hmem _ (by positivity)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
  have hFnn : 0 ≤ frobeniusSq (realWeightedSecondMoment μ
      (fun ω => Real.exp (t^2*‖U ω‖^2/2)) U) := by unfold frobeniusSq; positivity
  rw [Real.sq_sqrt hFnn] at hsq
  have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ t^4)
  have hh := integral_sq_gaussianPartitionPerturbation_unbounded_le t U hU hκ ht hexp hcenter
  refine hh.trans (hm.trans_eq ?_)
  ring

/-- The scalar Gaussian likelihood has actual affine joint integrability for
every signal law; completing the square controls its integrated absolute value. -/
theorem integrable_unbounded_gaussianExponential_mix (t ρ σ : ℝ)
    (hrot : ρ^2+σ^2=1) (g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) :
    Integrable (fun z : EuclideanSpace ℝ ι × Ω =>
      gaussianExponential t (ρ • g+σ • z.1) (U z.2))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod μ) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι × Ω =>
      gaussianExponential t (ρ • g+σ • z.1) (U z.2)) := by unfold gaussianExponential; fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun ω => integrable_gaussianExponential_mix t ρ σ g (U ω), ?_⟩
  have he (ω : Ω) : (∫ h, ‖gaussianExponential t (ρ • g+σ • h) (U ω)‖
      ∂stdGaussian (EuclideanSpace ℝ ι)) = gaussianExponential (t*ρ) g (U ω) := by
    simp_rw [Real.norm_eq_abs, gaussianExponential, Real.abs_exp]
    exact integral_gaussianExponential_mehler t ρ σ hrot g (U ω)
  simpa only [he] using integrable_unbounded_gaussianExponential_section (μ := μ) (t*ρ) g U hU

/-- Mehler commutes with the actual scalar partition perturbation, with no
boundedness, centering or exponential-moment premise. -/
theorem gaussianMehler_unbounded_gaussianPartitionPerturbation (t ρ : ℝ)
    (hρ : |ρ| ≤ 1) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) :
    gaussianMehler ρ (gaussianPartitionPerturbation μ t U) =
      gaussianPartitionPerturbation μ (t*ρ) U := by
  have hsq : ρ^2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hrot : ρ^2+(Real.sqrt (1-ρ^2))^2=1 := by rw [Real.sq_sqrt (by linarith)]; ring
  funext g
  have hj := integrable_unbounded_gaussianExponential_mix (μ := μ) t ρ _ hrot g U hU
  have hn : Integrable (fun h => gaussianWeightedNumerator μ t (fun _ => 1) U
      (ρ • g+Real.sqrt (1-ρ^2) • h)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa only [gaussianWeightedNumerator, one_mul] using hj.integral_prod_left
  unfold gaussianMehler gaussianPartitionPerturbation
  rw [integral_sub hn (integrable_const _)]
  simp only [gaussianWeightedNumerator, one_mul]
  rw [integral_integral_swap hj]
  simp_rw [integral_gaussianExponential_mehler t ρ _ hrot]
  simp

/-- The scalar partition bound holds at every admissible real Gaussian order. -/
theorem gaussianPartitionPerturbation_unbounded_hypercontractive_scale (t ρ p : ℝ)
    (hp : 2 ≤ p) (hρ : |ρ| ≤ 1) (hρp : (p-1)*ρ^2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (gaussianPartitionPerturbation μ (t*ρ) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianPartitionPerturbation μ (t*ρ) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (weightedSecondMomentGrowthConstant κ)*t^2*L) := by
  have hb := gaussianPartitionPerturbation_unbounded_scale t U hU hκ hK hL hR hKR hκR htR hexp hbudget hinit hcenter
  have hh := gaussianMehler_hypercontractive ρ p hp hρ hρp hb.1
  rw [gaussianMehler_unbounded_gaussianPartitionPerturbation t ρ hρ U hU] at hh
  exact ⟨hh.1, hh.2.trans hb.2⟩

end SqrtDiffusion.Posterior
