import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood
import SqrtDiffusion.Posterior.WeightedSecondMomentLogConvex

/-! Genuine unbounded Gaussian linear remainders. The exact no-cutoff replica
statement was independently reviewed by `upper_hygiene` and approved before
implementation. Source radius/covariance estimates and normalization are
subsequent consumers of this raw remainder identity. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Every polynomial envelope below the supplied exponential rate is genuinely
integrable; no bounded-support or tail premise is introduced. -/
theorem integrable_norm_rpow_mul_exp_norm_sq
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c a p : ℝ} (hp : 0 ≤ p) (ha : a < c)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ) :
    Integrable (fun ω => ‖U ω‖^p*Real.exp (a*‖U ω‖^2)) μ := by
  have hi := integrable_rpow_mul_exp_of_exponential
    (Θ := fun ω => ‖U ω‖^2) (by fun_prop) (fun _ => sq_nonneg _)
    (p := p/2) (a := c-a) (b := a) (by positivity) (by linarith)
    (by simpa only [add_sub_cancel] using hexp)
  refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
  have he : (‖U ω‖^2 : ℝ)^(p/2) = ‖U ω‖^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  dsimp only
  rw [he]

/-- A fixed signal's Gaussian remainder has a square-integral bounded by its
Gaussian exponential diagonal. This bound works at zero and negative amplitude. -/
theorem integral_sq_gaussianLinearRemainderKernel_le (t : ℝ)
    (u : EuclideanSpace ℝ ι) :
    (∫ g, (gaussianLinearRemainderKernel t g u)^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.exp (t^2*‖u‖^2) := by
  have hi := integral_gaussianLinearRemainderKernel_mul t u u
  rw [real_inner_self_eq_norm_sq] at hi
  simp only [← pow_two] at hi
  rw [hi]
  nlinarith [sq_nonneg t, sq_nonneg ‖u‖, mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)]

/-- Gaussian Cauchy--Schwarz bounds the absolute cross kernel by the product
of its two diagonal exponential envelopes. -/
theorem integral_abs_gaussianLinearRemainderKernel_mul_le (t : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    (∫ g, |gaussianLinearRemainderKernel t g u*gaussianLinearRemainderKernel t g v|
      ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.exp (t^2*‖u‖^2/2)*Real.exp (t^2*‖v‖^2/2) := by
  have hu := memLp_two_gaussianLinearRemainderKernel t u
  have hv := memLp_two_gaussianLinearRemainderKernel t v
  have hh := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
    (by simpa using hu) (by simpa using hv)
  have he (w : EuclideanSpace ℝ ι) :
      (∫ g, ‖gaussianLinearRemainderKernel t g w‖^(2 : ℝ)
        ∂stdGaussian (EuclideanSpace ℝ ι))^(1/(2 : ℝ)) ≤ Real.exp (t^2*‖w‖^2/2) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : (∫ g, ‖gaussianLinearRemainderKernel t g w‖^(2 : ℝ)
        ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ Real.exp (t^2*‖w‖^2) := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        integral_sq_gaussianLinearRemainderKernel_le t w
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hmono := mul_le_mul (he u) (he v) (by positivity) (Real.exp_nonneg _)
  simpa only [abs_mul, Real.norm_eq_abs] using hh.trans hmono

omit [IsProbabilityMeasure μ] in
/-- Each actual vector remainder section is Bochner integrable as soon as the
signal has a genuine second moment. -/
theorem integrable_gaussianVectorLinearRemainder_section (t : ℝ)
    (g : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hiU : Integrable U μ) (hi2 : Integrable (fun ω => ‖U ω‖^2) μ) :
    Integrable (fun ω => gaussianLinearRemainderKernel t g (U ω) • U ω) μ := by
  have hN := integrable_weighted_gaussianVector_section t g U (fun _ => 1)
    hU measurable_const (by simpa using hiU.norm)
  simp only [one_mul] at hN
  have hlin : Integrable (fun ω => (t*⟪U ω,g⟫) • U ω) μ := by
    refine (hi2.const_mul (|t| * ‖g‖)).mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hb := abs_real_inner_le_norm (U ω) g
    calc |t| * |⟪U ω,g⟫| * ‖U ω‖ ≤ |t| * (‖U ω‖*‖g‖)*‖U ω‖ := by
          gcongr
      _ = _ := by ring
  refine ((hN.sub hiU).sub hlin).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply, gaussianLinearRemainderKernel, sub_smul, one_smul]

/-- Joint absolute integrability of the unbounded signed remainder replica,
from a genuine exponential envelope rather than a fixed cutoff. -/
theorem integrable_gaussianVectorLinearReplica (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (henv : Integrable (gaussianVectorReplicaEnvelope t (fun _ => 1) U) μ) :
    Integrable (fun z : EuclideanSpace ℝ ι × (Ω × Ω) => ⟪U z.2.1,U z.2.2⟫ *
      (gaussianLinearRemainderKernel t z.1 (U z.2.1)*
        gaussianLinearRemainderKernel t z.1 (U z.2.2)))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.prod μ)) := by
  let f := fun z : EuclideanSpace ℝ ι × (Ω × Ω) => ⟪U z.2.1,U z.2.2⟫ *
    (gaussianLinearRemainderKernel t z.1 (U z.2.1)*gaussianLinearRemainderKernel t z.1 (U z.2.2))
  have hm : Measurable f := by
    dsimp [f]
    unfold gaussianLinearRemainderKernel gaussianExponential
    fun_prop
  have hi (p : Ω × Ω) : Integrable (fun g => f (g,p)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    dsimp [f]
    exact (integrable_gaussianLinearRemainderKernel_mul t (U p.1) (U p.2)).const_mul ⟪U p.1,U p.2⟫
  have hb (p : Ω × Ω) : (∫ g, ‖f (g,p)‖ ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      gaussianVectorReplicaEnvelope t (fun _ => 1) U p.1 *
        gaussianVectorReplicaEnvelope t (fun _ => 1) U p.2 := by
    have he : (∫ g, ‖f (g,p)‖ ∂stdGaussian (EuclideanSpace ℝ ι)) =
        |⟪U p.1,U p.2⟫| * (∫ g,
          |gaussianLinearRemainderKernel t g (U p.1)*gaussianLinearRemainderKernel t g (U p.2)|
          ∂stdGaussian (EuclideanSpace ℝ ι)) := by
      dsimp [f]
      simp only [abs_mul]
      rw [integral_const_mul]
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left
      (integral_abs_gaussianLinearRemainderKernel_mul_le t (U p.1) (U p.2))
      (abs_nonneg ⟪U p.1,U p.2⟫)
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (U p.1) (U p.2))
      (mul_nonneg (Real.exp_nonneg (t^2*‖U p.1‖^2/2))
        (Real.exp_nonneg (t^2*‖U p.2‖^2/2)))
    simpa only [gaussianVectorReplicaEnvelope, abs_one, one_mul, mul_mul_mul_comm] using h2
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi, ?_⟩
  refine (henv.mul_prod henv).mono' ?_ ?_
  · exact hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  · filter_upwards [] with p
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb p

/-- Exact replica identity and genuine Gaussian L² membership for the raw
unbounded vector remainder; all integrability follows from one exponential
moment. No centering hypothesis is needed. -/
theorem gaussianVectorLinearRemainder_unbounded_replica (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {c : ℝ}
    (hc : 0 < c) (ht : t^2 ≤ c/4)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ) :
    MemLp (gaussianVectorLinearRemainder μ t U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
    (∫ g, ‖gaussianVectorLinearRemainder μ t U g‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ p : Ω × Ω, ⟪U p.1,U p.2⟫ *
        (Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫) ∂μ.prod μ := by
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two, zero_mul, Real.exp_zero, mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := 0) (by norm_num) hc hexp
  have hiU : Integrable U μ :=
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hi2).integrable (by norm_num)
  have hdiag : Integrable (fun ω => (1 : ℝ)^2*‖U ω‖^2*Real.exp (t^2*‖U ω‖^2)) μ := by
    simpa only [Real.rpow_two, one_pow, one_mul] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := t^2) (by norm_num) (by linarith) hexp
  have henv := integrable_replicaEnvelope_of_diagonal t U (fun _ => 1) hU measurable_const hdiag
  have hj := integrable_gaussianVectorLinearReplica t U hU henv
  have heq (g : EuclideanSpace ℝ ι) : ‖gaussianVectorLinearRemainder μ t U g‖^2 =
      ∫ p : Ω × Ω, ⟪U p.1,U p.2⟫ *
        (gaussianLinearRemainderKernel t g (U p.1)*gaussianLinearRemainderKernel t g (U p.2))
        ∂μ.prod μ := by
    rw [gaussianVectorLinearRemainder, norm_integral_sq_eq_integral_prod_inner _
      (by unfold gaussianLinearRemainderKernel gaussianExponential; fun_prop)
      (integrable_gaussianVectorLinearRemainder_section t g U hU hiU hi2)]
    apply integral_congr_ae
    filter_upwards [] with p
    simp only [real_inner_smul_left, inner_smul_right]
    ring
  refine ⟨?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm
      (measurable_gaussianVectorLinearRemainder t U hU).aestronglyMeasurable).mpr
    simpa only [← heq] using hj.integral_prod_left
  · simp_rw [heq]
    rw [integral_integral_swap hj]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [integral_const_mul, integral_gaussianLinearRemainderKernel_mul]

/-- Global scalar Taylor control, without a unit-ball restriction. -/
theorem abs_exp_sub_one_sub_id_le_sq_mul_exp (x : ℝ) :
    |Real.exp x-1-x| ≤ x^2*Real.exp |x| := by
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have he : Complex.exp (x : ℂ) -
      ∑ m ∈ Finset.range 2, (x : ℂ)^m/(m.factorial : ℂ) = ((Real.exp x-1-x : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ, ← Complex.ofReal_exp]
    ring
  rw [he] at hh
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hh

/-- The raw unbounded linear remainder has its exact precision squared and
weighted Frobenius scale. The bound contains no cutoff remainder. -/
theorem integral_norm_sq_gaussianVectorLinearRemainder_unbounded_le (t : ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {c : ℝ}
    (hc : 0 < c) (ht : t^2 ≤ c/4)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ) :
    (∫ g, ‖gaussianVectorLinearRemainder μ t U g‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      t^4*frobeniusSq (realWeightedSecondMoment μ
        (fun ω => ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2)) U) := by
  let r := fun ω => ‖U ω‖*Real.exp (t^2*‖U ω‖^2/2)
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hr0 : ∀ ω, 0 ≤ r ω := fun _ => by dsimp [r]; positivity
  have hi3 : Integrable (fun ω => r ω*‖U ω‖^2) μ := by
    have hi := integrable_norm_rpow_mul_exp_norm_sq U hU
      (p := 3) (a := t^2/2) (by norm_num) (by nlinarith [sq_nonneg t]) hexp
    refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp [r]
    rw [Real.rpow_ofNat]
    rw [show t^2/2*‖U ω‖^2 = t^2*‖U ω‖^2/2 by ring]
    ring
  obtain ⟨hiF, hF⟩ := integral_prod_weighted_inner_sq_eq_frobenius r U hr hU hr0 hi3
  have hpoint (p : Ω × Ω) :
      |⟪U p.1,U p.2⟫ * (Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫)| ≤
        t^4*(r p.1*r p.2*⟪U p.1,U p.2⟫^2) := by
    let C := ⟪U p.1,U p.2⟫
    have hC := abs_real_inner_le_norm (U p.1) (U p.2)
    have hhalf : |C| ≤ (‖U p.1‖^2+‖U p.2‖^2)/2 := by
      have hs := sq_nonneg (‖U p.1‖-‖U p.2‖)
      dsimp [C]
      nlinarith
    have he : Real.exp (t^2*|C|) ≤
        Real.exp (t^2*‖U p.1‖^2/2)*Real.exp (t^2*‖U p.2‖^2/2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hhalf (sq_nonneg t)]
    have h1 := mul_le_mul_of_nonneg_left
      (abs_exp_sub_one_sub_id_le_sq_mul_exp (t^2*C)) (abs_nonneg C)
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h1
    have h2 : |C| * (t^2*C)^2 = t^4*C^2*|C| := by ring
    calc
      _ ≤ |C| * ((t^2*C)^2*Real.exp (t^2*|C|)) := by simpa only [abs_mul] using h1
      _ = t^4*C^2*|C| * Real.exp (t^2*|C|) := by rw [← mul_assoc, h2]
      _ ≤ t^4*C^2*(‖U p.1‖*‖U p.2‖)*
          (Real.exp (t^2*‖U p.1‖^2/2)*Real.exp (t^2*‖U p.2‖^2/2)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hC (by positivity)) he
          (Real.exp_nonneg _) (by positivity)
      _ = _ := by dsimp [r, C]; ring
  have hiR : Integrable (fun p : Ω × Ω =>
      ⟪U p.1,U p.2⟫ * (Real.exp (t^2*⟪U p.1,U p.2⟫)-1-t^2*⟪U p.1,U p.2⟫)) (μ.prod μ) :=
    (hiF.const_mul (t^4)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hpoint p)
  rw [(gaussianVectorLinearRemainder_unbounded_replica t U hU hc ht hexp).2]
  calc
    _ ≤ ∫ p : Ω × Ω, t^4*(r p.1*r p.2*⟪U p.1,U p.2⟫^2) ∂μ.prod μ :=
      integral_mono hiR (hiF.const_mul _) (fun p => (le_abs_self _).trans (hpoint p))
    _ = _ := by rw [integral_const_mul, hF]

end SqrtDiffusion.Posterior
