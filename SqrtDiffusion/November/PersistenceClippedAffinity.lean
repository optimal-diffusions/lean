import SqrtDiffusion.November.PersistenceNamedEndpoint

open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Probability
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def physicalGaussianShift (a : E) := (stdGaussian E).map (fun g => g+a)

instance physicalGaussianShift_prob (a : E) : IsProbabilityMeasure (physicalGaussianShift a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.add_const a).aemeasurable).mpr inferInstance

theorem physicalGaussianShift_ac (a : E) : physicalGaussianShift a ≪ stdGaussian E := by
  rw [physicalGaussianShift,window_shiftedGaussian]
  exact withDensity_absolutelyContinuous _ _

theorem physicalGaussianShift_sqrt (a : E) :
    sqrtDensity (physicalGaussianShift a) (stdGaussian E)=ᵐ[stdGaussian E]
      (fun g => exp ((inner ℝ a g-‖a‖^2/2)/2)) := by
  rw [physicalGaussianShift,window_shiftedGaussian]
  have d := Measure.rnDeriv_withDensity (stdGaussian E)
    (show Measurable (fun g => windowExp (inner ℝ a g-‖a‖^2/2)) by unfold windowExp;fun_prop)
  filter_upwards [d] with g hg
  rw [sqrtDensity,hg,windowExp,ENNReal.toReal_ofReal (exp_pos _).le,←exp_half]

/-- Exact unhalved squared Hellinger of two Gaussian innovations with the
same covariance, in standardized coordinates. -/
theorem physicalGaussianShift_hellinger (a b : E) :
    squaredHellinger (physicalGaussianShift a) (physicalGaussianShift b)=2*(1-exp (-‖a-b‖^2/8)) := by
  let γ := stdGaussian E
  let r := fun c : E => sqrtDensity (physicalGaussianShift c) γ
  let m := (1/2:ℝ) • (a+b)
  let k := exp (-‖a-b‖^2/8)
  have unit (c : E) : (∫ x,r c x^2 ∂γ)=1 := by
    simpa [r,γ] using integral_sq_sqrtDensity (physicalGaussianShift c) (stdGaussian E) (physicalGaussianShift_ac c)
  have integ (c : E) : Integrable (fun x => r c x^2) γ := (memLp_sqrtDensity _ _).integrable_sq
  have product : ∀ᵐ x ∂γ,r a x*r b x=k*r m x^2 := by
    filter_upwards [physicalGaussianShift_sqrt a,physicalGaussianShift_sqrt b,physicalGaussianShift_sqrt m] with x ha hb hm
    dsimp only [r,γ];rw [ha,hb,hm]
    dsimp only [k]
    rw [show exp ((inner ℝ m x-‖m‖^2/2)/2)^2=exp (inner ℝ m x-‖m‖^2/2) by rw [sq,←exp_add,add_halves],←exp_add,←exp_add]
    congr 1
    dsimp only [m]
    rw [real_inner_smul_left,inner_add_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real]
    ring
  rw [squaredHellinger_eq_integral _ _ γ (physicalGaussianShift_ac a) (physicalGaussianShift_ac b)]
  have ae : (fun x => (r a x-r b x)^2)=ᵐ[γ] (fun x => r a x^2+r b x^2-(2*k)*r m x^2) := by
    filter_upwards [product] with x hx
    nlinarith only [hx]
  have it : Integrable (fun x => r a x^2+r b x^2) γ := (integ a).add (integ b)
  rw [show (∫ x,(sqrtDensity (physicalGaussianShift a) γ x-sqrtDensity (physicalGaussianShift b) γ x)^2 ∂γ)=_ from integral_congr_ae ae,
    integral_sub it ((integ m).const_mul (2*k)),integral_add (integ a) (integ b),integral_const_mul,unit,unit,unit]
  dsimp [k];ring

/-- One frozen physical Euler cell, relative to its common affine reference:
the two standardized shifts use the exact and clipped residual at the same
start. The energy is precisely the squared overflow. -/
theorem physical_exact_clipped_cell {η Δ R : ℝ} (he : 0<η) (hΔ : 0≤Δ) (hR : 0≤R) (g : E) :
    let a := sqrt (Δ/(2*η)) • g
    let b := sqrt (Δ/(2*η)) • windowClip R g
    squaredHellinger (physicalGaussianShift a) (physicalGaussianShift b)=
      2*(1-exp (-(Δ*max (‖g‖-R) 0^2/(16*η)))) ∧
    squaredHellinger (physicalGaussianShift a) (physicalGaussianShift b)≤Δ*max (‖g‖-R) 0^2/(8*η) := by
  intro a b
  have j := physicalGaussianShift_hellinger a b
  have norm : ‖a-b‖^2=Δ/(2*η)*max (‖g‖-R) 0^2 := by
    dsimp only [a,b];rw [←smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by positivity),windowClip_overflow hR]
  rw [norm,show -(Δ/(2*η)*max (‖g‖-R) 0^2)/8 = -(Δ*max (‖g‖-R) 0^2/(16*η)) by ring] at j
  refine ⟨j,?_⟩
  rw [j]
  linarith only [add_one_le_exp (-(Δ*max (‖g‖-R) 0^2/(16*η))),show Δ*max (‖g‖-R) 0^2/(8*η)=2*(Δ*max (‖g‖-R) 0^2/(16*η)) by ring]

end SqrtDiffusion.November
