import SqrtDiffusion.Posterior.GaussianUnboundedLinearScale

/-! Exact unbounded Mehler commutation and real-order raw remainder bounds.
The statements were independently reviewed by `upper_hygiene` and approved
before implementation. Hypercontractivity is the existing proved theorem;
no historical axiom exception is used. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Genuine affine joint Bochner integrability for the unbounded remainder,
from the first two signal moments and Gaussian first-moment integrability. -/
theorem integrable_gaussianVectorLinearRemainder_mix (t ρ σ : ℝ)
    (hrot : ρ^2+σ^2=1) (g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hU2 : MemLp U 2 μ) :
    Integrable (fun z : EuclideanSpace ℝ ι × Ω =>
      gaussianLinearRemainderKernel t (ρ • g+σ • z.1) (U z.2) • U z.2)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod μ) := by
  have hiU := hU2.integrable (by norm_num)
  have hi2 := hU2.integrable_norm_pow'
  have hN := integrable_weighted_gaussianVector_mix t ρ σ hrot g U (fun _ => 1)
    hU measurable_const (by simpa using hiU.norm)
  simp only [one_mul] at hN
  have hconst := hiU.comp_snd (stdGaussian (EuclideanSpace ℝ ι))
  have hG : Integrable (fun h : EuclideanSpace ℝ ι => |t| * (|ρ| * ‖g‖+|σ| * ‖h‖))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_const _).add ((IsGaussian.integrable_id
      (μ := stdGaussian (EuclideanSpace ℝ ι))).norm.const_mul |σ|)).const_mul |t|
  have hlin : Integrable (fun z : EuclideanSpace ℝ ι × Ω =>
      (t*⟪U z.2,ρ • g+σ • z.1⟫) • U z.2)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod μ) := by
    refine (hG.mul_prod hi2).mono' ?_ ?_
    · have hm : Measurable (fun z : EuclideanSpace ℝ ι × Ω =>
          (t*⟪U z.2,ρ • g+σ • z.1⟫) • U z.2) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [] with z
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hin := abs_real_inner_le_norm (U z.2) (ρ • g+σ • z.1)
      have hnorm : ‖ρ • g+σ • z.1‖ ≤ |ρ| * ‖g‖+|σ| * ‖z.1‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (ρ • g) (σ • z.1)
      calc
        |t| * |⟪U z.2,ρ • g+σ • z.1⟫| * ‖U z.2‖ ≤
            |t| * (‖U z.2‖*‖ρ • g+σ • z.1‖)*‖U z.2‖ := by gcongr
        _ ≤ |t| * (‖U z.2‖*(|ρ| * ‖g‖+|σ| * ‖z.1‖))*‖U z.2‖ := by gcongr
        _ = _ := by ring
  refine ((hN.sub hconst).sub hlin).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, gaussianLinearRemainderKernel, sub_smul, one_smul]

/-- Mehler commutes with the actual vector remainder under genuine second
moment integrability. The signal need not be centered or bounded. -/
theorem gaussianMehler_unbounded_gaussianVectorLinearRemainder (t ρ : ℝ)
    (hρ : |ρ| ≤ 1) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hU2 : MemLp U 2 μ) :
    gaussianMehler ρ (gaussianVectorLinearRemainder μ t U) =
      gaussianVectorLinearRemainder μ (t*ρ) U := by
  have hsq : ρ^2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hrot : ρ^2+(Real.sqrt (1-ρ^2))^2=1 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  funext g
  unfold gaussianMehler gaussianVectorLinearRemainder
  rw [integral_integral_swap
    (integrable_gaussianVectorLinearRemainder_mix t ρ _ hrot g U hU hU2)]
  simp_rw [integral_smul_const, integral_gaussianLinearRemainderKernel_mehler t ρ _ hrot]

/-- Proven Gaussian hypercontractivity transfers the no-cutoff raw L² bound
to every admissible real order. -/
theorem gaussianVectorLinearRemainder_unbounded_hypercontractive_scale (t ρ p : ℝ)
    (hp : 2 ≤ p) (hρ : |ρ| ≤ 1) (hρp : (p-1)*ρ^2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (gaussianVectorLinearRemainder μ (t*ρ) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianVectorLinearRemainder μ (t*ρ) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (weightedSecondMomentGrowthConstant κ)*t^2*R*L) := by
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two, zero_mul, Real.exp_zero, mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := 0) (by norm_num) hκ hexp
  have hU2 := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hi2
  have hb := gaussianVectorLinearRemainder_unbounded_scale t U hU hκ hK hL hR hKR hκR htR hexp hbudget hinit
  have hh := gaussianMehler_hypercontractive ρ p hp hρ hρp hb.1
  rw [gaussianMehler_unbounded_gaussianVectorLinearRemainder t ρ hρ U hU hU2] at hh
  exact ⟨hh.1, hh.2.trans hb.2⟩

/-- Actual precision and every real moment order retain the sharp raw
`a*p*R*L` scale, with no amplitude floor. -/
theorem gaussianVectorLinearRemainder_unbounded_precision (a p : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4/κ ≤ R^2) (hap : a*p*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (gaussianVectorLinearRemainder μ (Real.sqrt a) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianVectorLinearRemainder μ (Real.sqrt a) U) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.exp (weightedSecondMomentGrowthConstant κ)*a*p*R*L) := by
  let t := Real.sqrt a*Real.sqrt (p-1)
  let ρ := 1/Real.sqrt (p-1)
  have hp1 : 0 < p-1 := by linarith
  have hs : 1 ≤ Real.sqrt (p-1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ p-1 by linarith)
  have hsp : 0 < Real.sqrt (p-1) := Real.sqrt_pos.mpr hp1
  have hρ : |ρ| ≤ 1 := by
    dsimp [ρ]
    rw [abs_of_pos (one_div_pos.mpr hsp), div_le_iff₀ hsp]
    simpa only [one_mul] using hs
  have hρp : (p-1)*ρ^2 ≤ 1 := by
    dsimp [ρ]
    rw [div_pow, Real.sq_sqrt hp1.le]
    simp [hp1.ne']
  have ht : t^2 = a*(p-1) := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hp1.le]
  have htR : t^2*R^2 ≤ 1 := by rw [ht]; nlinarith [mul_nonneg ha.le (sq_nonneg R)]
  have htr : t*ρ = Real.sqrt a := by dsimp [t, ρ]; field_simp
  have hb := gaussianVectorLinearRemainder_unbounded_hypercontractive_scale t ρ p hp hρ hρp
    U hU hκ hK hL hR hKR hκR htR hexp hbudget hinit
  rw [htr] at hb
  refine ⟨hb.1, hb.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [ht]
  have hcoef : 0 ≤ Real.exp (weightedSecondMomentGrowthConstant κ)*R*L := by positivity
  nlinarith [mul_nonneg hcoef ha.le]

end SqrtDiffusion.Posterior
