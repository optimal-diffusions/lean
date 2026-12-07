import SqrtDiffusion.November.RebuiltOccupationTail
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Monotonicity of the occupation threshold in the deterministic horizon,
followed by the original log-confidence schedule. -/
theorem rebuilt_sampler_covariance_occupation (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a b δ d ξ L₀ : ℝ} (hd0 : 0≤D) (second : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (eta0 : 0≤η) (eta1 : η≤1) (ab : a<b) (δpos : 0<δ) (δmax : δ≤1)
    (clock : b≤-log δ/2) (cover : intrinsicDimension (Fintype.card ι) δ μ.support≤d)
    (dimension : 1≤(Fintype.card ι:ℝ)) (ξpos : 0<ξ) (ξmax : ξ≤1/2) :
    let n : ℝ := Fintype.card ι
    let L := log (n/(δ*ξ^2))/2
    let P := (outputLaw μ a).prod (vectorPathLaw ab.le ι)
    let Z := fun r p ↦ forcingExtension ab.le (reverseSolutionPath μ hd0 second eta0 ab.le p) r
    RebuiltReverseInputs μ hd0 second eta0 ab.le d (4*L) →
    b-a≤L → L≤L₀ →
    P.real {p | 48640000000000*L₀*(sqrt d+L₀)≤∫ r in a..b,sqrt (covarianceEnergy μ r (Z r p))} ≤ ξ^2 := by
  intro n L P Z phys len scale
  let x := n/(δ*ξ^2)
  have npos : 0<n := lt_of_lt_of_le zero_lt_one dimension
  have den : 0<δ*ξ^2 := by positivity
  have quarter : ξ^2≤1/4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ξmax) (add_nonneg (show 0≤1/2 by norm_num) ξpos.le)]
  have x4 : 4≤x := (le_div_iff₀ den).mpr (by nlinarith only [dimension,quarter,mul_le_mul_of_nonneg_right δmax (sq_nonneg ξ)])
  have xpos : 0<x := by linarith
  have logbound : 1≤log x := (le_log_iff_exp_le xpos).mpr (exp_one_lt_three.le.trans (by linarith only [x4]))
  have conf : 2≤4*L := by change 2≤4*(log x/2);linarith only [logbound]
  have hl : 0≤L := by linarith
  have ep : exp (-(4*L))≤ξ^2 := by
    have p := exp_le_exp.mpr (show -(4*L)≤ -(2*L) by linarith only [hl])
    have eq : exp (-(2*L))=δ*ξ^2/n := by
      change exp (-(2*(log x/2)))=_
      rw [show 2*(log x/2)=log x by ring,exp_neg,exp_log xpos]
      exact inv_div _ _
    have numerator := mul_le_mul_of_nonneg_right δmax (sq_nonneg ξ)
    have denominator := mul_le_mul_of_nonneg_right dimension (sq_nonneg ξ)
    exact p.trans (eq.le.trans ((div_le_iff₀ npos).mpr (by nlinarith only [numerator,denominator])))
  have tail := rebuilt_physical_occupation_tail μ hd0 second eta0 eta1 ab δpos clock cover conf phys
  have dpos := zero_le_one.trans ((one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans cover)
  let T := b-a
  have tpos : 0≤T := sub_nonneg.mpr ab.le
  have hqa : 0≤4*L+T := by positivity
  have rad := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul len (add_le_add_right len (4*L)) hqa hl) dpos)
  have lin := mul_le_mul_of_nonneg_right len (sqrt_nonneg (4*L))
  have budget := sampler_occupation_threshold conf dpos
  have env := mul_le_mul scale (add_le_add_right scale (sqrt d)) (add_nonneg (sqrt_nonneg d) hl) (hl.trans scale)
  apply (measureReal_mono (μ:=P) _).trans (tail.trans ep)
  intro p hp
  change 2560000000000*(sqrt (T*(4*L+T)*d)+T*sqrt (4*L)+(4*L)^2)≤_
  change 48640000000000*L₀*(sqrt d+L₀)≤_ at hp
  linarith only [rad,lin,budget,env,hp]

end SqrtDiffusion.November
