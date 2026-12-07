import SqrtDiffusion.November.PersistenceAdaptedLikelihood
import SqrtDiffusion.November.PersistenceGaussianGuide

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Euclidean projection to radius R, including R=0. -/
def windowClip (R : ℝ) (x : E) : E := min 1 (R/‖x‖) • x

theorem measurable_windowClip (R : ℝ) : Measurable (windowClip R : E → E) := by
  unfold windowClip;fun_prop

theorem windowClip_norm {R : ℝ} (hR : 0≤R) (x : E) : ‖windowClip R x‖=min R ‖x‖ := by
  by_cases hx : x=0
  · simp [hx,windowClip,hR]
  have pos := norm_pos_iff.mpr hx
  rw [windowClip,norm_smul,Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR pos.le)),
    min_mul_of_nonneg _ _ pos.le,one_mul,div_mul_cancel₀ _ pos.ne',min_comm]

theorem windowClip_overflow {R : ℝ} (hR : 0≤R) (y : E) :
    ‖y-windowClip R y‖=max (‖y‖-R) 0 := by
  by_cases hy : y=0
  · simp [hy,windowClip,neg_nonpos.mpr hR]
  have ny := norm_pos_iff.mpr hy
  by_cases b : ‖y‖≤R
  · have h : 1≤R/‖y‖ := (le_div_iff₀ ny).mpr (by simpa using b)
    simp [windowClip,min_eq_left h,max_eq_right (sub_nonpos.mpr b)]
  · have lt := lt_of_not_ge b
    rw [windowClip,min_eq_right ((div_le_one ny).mpr lt.le),
      show y-(R/‖y‖) • y = (1-R/‖y‖) • y by rw [sub_smul,one_smul],norm_smul]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one ny).mpr lt.le)),sub_mul,one_mul,div_mul_cancel₀ _ ny.ne',
      max_eq_left (sub_nonneg.mpr lt.le)]

/-- The actual exact-cache forcing in (guiding-forcing). Its time argument
is elapsed time. The material derivative is evaluated via the reverse ODE. -/
def persistenceForce (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H) (z : E) (τ : ℝ) :=
  let v := (1-η)*τ
  ((1+η)*exp τ) • posteriorMean π₀ s z+
    ((1-η)*exp (-(η*τ))) • (posteriorMean π₀ (s+v) (startFlow π₀ hD hm s H hH z v)-
      exp v • posteriorMean π₀ s z)

def persistenceClipField (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H)
    (z : E) (τ : ℝ) (y : E) :=
  windowClip R ((1+η) • posteriorMean π₀ (s+τ) y-persistenceForce π₀ hD hm s H η hH z τ)

/-- A frozen drift over Δ units of physical time, written as a standardized
increment of Brownian motion on the guide's integrating-factor clock. -/
def persistenceCellShift (η t Δ : ℝ) (g : E) :=
  (exp (η*t)*Δ/sqrt (guideClock η (t+Δ)-guideClock η t)) • g

theorem persistenceCellShift_energy {η t Δ R : ℝ} (he : 0<η) (hd : 0≤Δ)
    (g : E) (hR : ‖g‖≤R) :
    ‖persistenceCellShift η t Δ g‖^2≤Δ*R^2/(2*η) := by
  rcases eq_or_lt_of_le hd with rfl|hd
  · simp [persistenceCellShift]
  let b := exp (η*t)
  let c := guideClock η (t+Δ)-guideClock η t
  have identity : c=b^2*(exp (2*η*Δ)-1) := by
    dsimp [c,b,guideClock]
    rw [show 2*(η*(t+Δ))=η*t+η*t+2*η*Δ by ring,show 2*(η*t)=η*t+η*t by ring,exp_add,exp_add,pow_two];ring
  have bound : b^2*(2*η*Δ)≤c := by
    rw [identity];apply mul_le_mul_of_nonneg_left _ (sq_nonneg _);linarith only [add_one_le_exp (2*η*Δ)]
  have pos : 0<c := lt_of_lt_of_le (by dsimp [b];positivity) bound
  have ng := pow_le_pow_left₀ (norm_nonneg g) hR 2
  change ‖(b*Δ/sqrt c) • g‖^2≤_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt pos.le]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ pos).mpr
  nlinarith only [mul_le_mul_of_nonneg_right bound (mul_nonneg hd.le (sq_nonneg R)),
    mul_le_mul_of_nonneg_left ng (show 0≤(b*Δ)^2*(2*η) by positivity)]

end SqrtDiffusion.November
