import SqrtDiffusion.November.WindowPosteriorPairGram
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def windowTilt (a : ℝ) (β g x : E) : ℝ :=
  sqrt a*⟪x,g⟫_ℝ-a*‖x‖^2/2+a*⟪β,x⟫_ℝ

/-- Posterior at the actual affine Gaussian query, on the original signal
variable. The offset of the anchor is measured relative to the nominal mean. -/
theorem window_affine_posterior_tilt (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u a b : ℝ) (x y anchor g : E) (hb : 0<b) (prec : b^2=1+a)
    (obs : b • y = x+a • anchor+sqrt a • g) :
    posterior π₀ (u+log b) y = (posterior π₀ u x).tilted
      (fun v ↦ windowTilt a (anchor-posteriorMean π₀ u x) g (posteriorFluctuation π₀ u x v)) := by
  let m := posteriorMean π₀ u x
  let old := fun v : E ↦ -‖x-exp u • v‖^2/2
  let new := fun v : E ↦ -‖y-exp (u+log b) • v‖^2/2
  let W := fun v : E ↦ windowTilt a (anchor-m) g (exp u • v-m)
  let c := (old 0+W 0)-new 0
  have eq : old+W = new+(fun _ ↦ c) := by
    funext v
    let Y := exp u • v
    have obs' := congrArg (fun t ↦ ⟪t,Y⟫_ℝ) obs
    simp only [inner_smul_left,conj_trivial,inner_add_left] at obs'
    have scale : exp (u+log b) • v = b • Y := by
      dsimp [Y];rw [exp_add,exp_log hb,smul_smul,mul_comm]
    dsimp only [c,Pi.add_apply,old,new,W]
    simp only [scale,smul_zero,sub_zero,zero_sub,windowTilt,inner_neg_left,inner_neg_right,norm_neg]
    change -‖x-Y‖^2/2 + _ = _
    simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_smul_right,
      norm_smul,Real.norm_of_nonneg hb.le,mul_pow,prec]
    dsimp only [Y] at *
    rw [real_inner_comm g (exp u • v),real_inner_comm m (exp u • v)]
    simp only [norm_smul,mul_pow,real_inner_smul_right] at obs' ⊢
    nlinarith only [obs']
  have io : Integrable (fun v ↦ exp (old v)) π₀ := integrable_quadraticWeight π₀ _ _
  have ine : Integrable (fun v ↦ exp (new v)) π₀ := integrable_quadraticWeight π₀ _ _
  let : IsProbabilityMeasure (π₀.tilted new) := isProbabilityMeasure_tilted ine
  change π₀.tilted new = (π₀.tilted old).tilted W
  rw [tilted_tilted io,eq,←tilted_tilted ine,tilted_const]

/-- A deterministic lower bound on the Gaussian posterior normalizer valid
for every observation vector, including zero precision. -/
theorem window_tilt_normalizer {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω → E) (mU : Measurable U) (hU : MemLp U 2 ν) (mean : ∫ x,U x ∂ν=0)
    (a : ℝ) (β g : E) (ha : 0≤a) :
    let W := fun x ↦ windowTilt a β g (U x)
    Integrable (fun x ↦ exp (W x)) ν ∧ exp (-a*(∫ x,‖U x‖^2 ∂ν)/2) ≤ ∫ x,exp (W x) ∂ν := by
  intro W
  have eg := (hU.inner_const (𝕜 := ℝ) g).integrable one_le_two
  have eb := (hU.const_inner (𝕜 := ℝ) β).integrable one_le_two
  have en := hU.norm.integrable_sq
  have iW : Integrable W ν := ((eg.const_mul (sqrt a)).sub ((en.const_mul a).div_const 2)).add (eb.const_mul a)
  have bnd x : W x ≤ (‖g‖+sqrt a*‖β‖)^2/2 := by
    have b1 := mul_le_mul_of_nonneg_left (real_inner_le_norm (U x) g) (sqrt_nonneg a)
    have b2 := mul_le_mul_of_nonneg_left (real_inner_le_norm β (U x)) ha
    have sq := sq_nonneg (sqrt a*‖U x‖-(‖g‖+sqrt a*‖β‖))
    dsimp [W,windowTilt];nlinarith only [b1,b2,sq,congrArg (· * ‖U x‖^2) (sq_sqrt ha),
      congrArg (· * (‖β‖*‖U x‖)) (sq_sqrt ha)]
  have mW : Measurable W := by dsimp [W,windowTilt];fun_prop
  have i : Integrable (fun x ↦ exp (W x)) ν := (integrable_const (exp ((‖g‖+sqrt a*‖β‖)^2/2))).mono'
    mW.exp.aestronglyMeasurable (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_le_exp.mpr (bnd x))
  have μg : (∫ x,⟪U x,g⟫_ℝ ∂ν)=0 := by
    simp_rw [real_inner_comm g]
    rw [integral_inner (hU.integrable one_le_two),mean,inner_zero_right]
  have μβ : (∫ x,⟪β,U x⟫_ℝ ∂ν)=0 := by rw [integral_inner (hU.integrable one_le_two),mean,inner_zero_right]
  have m : ∫ x,W x ∂ν = -a*(∫ x,‖U x‖^2 ∂ν)/2 := by
    dsimp [W,windowTilt]
    have isub : Integrable (fun x ↦ sqrt a*⟪U x,g⟫_ℝ-a*‖U x‖^2/2) ν := (eg.const_mul _).sub ((en.const_mul _).div_const _)
    rw [integral_add isub (eb.const_mul _),
      integral_sub (eg.const_mul _) ((en.const_mul _).div_const _),integral_div,integral_const_mul,
      integral_const_mul,integral_const_mul,μg,μβ]
    ring
  refine ⟨i,?_⟩
  rw [←m]
  exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) iW i

end SqrtDiffusion.November
