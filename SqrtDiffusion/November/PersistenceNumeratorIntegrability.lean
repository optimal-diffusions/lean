import SqrtDiffusion.November.PersistenceResidualNumerator
import SqrtDiffusion.Channel.GaussianNormSquareMGF

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Gaussian integrability of the vector likelihood numerator at the manuscript
precision. The temporary envelope is used only for finiteness. -/
theorem persistence_numerator_memLp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u a γ q : ℝ} (x c : E) (ha : 0≤a) (hc : 0<γ) (hq : 0<q) (prec : 2*q*a<γ) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    Integrable (fun t => exp (γ*‖U t‖^2)) ν →
    MemLp (persistenceTiltNumerator π₀ u a x c) (ENNReal.ofReal q) (stdGaussian E) := by
  intro U ν ie
  let β := c-posteriorMean π₀ u x
  let M := fun t => exp (γ*‖U t‖^2/2)
  let m := fun t => M t*‖U t‖
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have mM : Measurable M := by dsimp [M];fun_prop
  have hm : MemLp M 2 ν := by
    apply (memLp_two_iff_integrable_sq mM.aestronglyMeasurable).mpr
    convert ie using 1
    funext t
    dsimp [M];rw [←exp_nat_mul];congr 1;norm_num;ring
  have lu : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have im : Integrable m ν := hm.integrable_mul lu.norm
  let b := a^2/γ*‖β‖^2
  let K := exp b*(∫ t,m t ∂ν)
  have m0 t : 0≤m t := mul_nonneg (exp_pos _).le (norm_nonneg _)
  have k0 : 0≤K := mul_nonneg (exp_pos _).le (integral_nonneg m0)
  have obs (g t : E) : windowTilt a β g (U t)≤(a/γ*‖g‖^2+b)+γ*‖U t‖^2/2 := by
    have g1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (U t) g) (sqrt_nonneg a)
    have g2 := mul_le_mul_of_nonneg_left (real_inner_le_norm β (U t)) ha
    dsimp only [windowTilt,b]
    apply (mul_le_mul_iff_right₀ hc).mp
    field_simp [hc.ne']
    nlinarith only [sq_nonneg (γ*‖U t‖-2*sqrt a*‖g‖),sq_nonneg (γ*‖U t‖-2*a*‖β‖),
      mul_le_mul_of_nonneg_right g1 hc.le,mul_le_mul_of_nonneg_right g2 hc.le,
      mul_nonneg (mul_nonneg hc.le ha) (sq_nonneg ‖U t‖),congrArg (· * ‖g‖^2) (sq_sqrt ha)]
  let N := persistenceTiltNumerator π₀ u a x c
  have mN : Measurable N := by
    let W := fun z : E×E => exp (windowTilt a β z.1 (U z.2)) • U z.2
    have mw : Measurable W := by dsimp [W,windowTilt];fun_prop
    exact (mw.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have bound (g : E) : ‖N g‖≤K*exp (a/γ*‖g‖^2) := by
    let k := exp (a/γ*‖g‖^2+b)
    have dom := norm_integral_le_of_norm_le (μ:=ν) (f:=fun t => exp (windowTilt a β g (U t)) • U t)
      (im.const_mul k) (ae_of_all _ (fun t => by
        rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
        change _≤k*(M t*‖U t‖)
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [k,M];rw [←exp_add]
        exact exp_le_exp.mpr (obs g t)))
    apply dom.trans_eq
    change (∫ t,k*m t ∂ν)=_
    rw [integral_const_mul]
    dsimp only [k,K];rw [exp_add];ring
  have ga := integrable_stdGaussian_exp_norm_sq (ι:=ι) (q*a/γ) ((div_lt_iff₀ hc).mpr (by linarith))
  have lp : MemLp (fun g : E => exp (a/γ*‖g‖^2)) (ENNReal.ofReal q) (stdGaussian E) := by
    apply (integrable_norm_rpow_iff (by fun_prop) (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
    simp_rw [ENNReal.toReal_ofReal hq.le,Real.norm_of_nonneg (exp_pos _).le,←exp_mul]
    convert ga using 1
    funext g;congr 1;ring
  exact (lp.const_mul K).mono' mN.aestronglyMeasurable (ae_of_all _ bound)

end SqrtDiffusion.November
