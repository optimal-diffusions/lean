import SqrtDiffusion.November.PersistenceFirstOverflow

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Channel SqrtDiffusion.Probability
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def persistenceTri (r : ℝ) := (r-1)^2/(1+r)

theorem persistenceTri_bounds {r : ℝ} (hr : 0≤r) :
    (sqrt r-1)^2≤persistenceTri r ∧ persistenceTri r≤1+r := by
  have eq := sq_sqrt hr
  constructor
  · unfold persistenceTri
    apply (le_div_iff₀ (by positivity : 0<1+r)).mpr
    nlinarith only [mul_nonneg (sqrt_nonneg r) (sq_nonneg (sqrt r-1)),eq,
      congrArg (fun a : ℝ => a*r) eq,congrArg (fun a : ℝ => a*sqrt r) eq]
  · unfold persistenceTri
    apply (div_le_iff₀ (by positivity : 0<1+r)).mpr
    nlinarith

/-- Bounded curvature of triangular discrimination after a likelihood
update. The tangent term has zero conditional mean. -/
theorem persistenceTri_update {r l : ℝ} (hr : 0≤r) (hl : 0≤l) :
    persistenceTri (r*l)≤persistenceTri r+(1-4/(1+r)^2)*r*(l-1)+4*(sqrt l-1)^2 := by
  have a : 0<1+r := by positivity
  have b : 0<1+r*l := by positivity
  have eq : persistenceTri (r*l) = persistenceTri r+(1-4/(1+r)^2)*r*(l-1)+
      4*r^2*(l-1)^2/((1+r)^2*(1+r*l)) := by
    unfold persistenceTri
    field_simp
    ring
  rw [eq,add_le_add_iff_left]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos a) b)).mpr
  have e : l-1=(sqrt l-1)*(sqrt l+1) := by nlinarith [sq_sqrt hl]
  rw [e,mul_pow]
  have q : r*(sqrt l+1)^2≤(1+r)*(1+r*l) := by
    nlinarith only [sq_nonneg (1-r*sqrt l),congrArg (fun t : ℝ => t*r^2) (sq_sqrt hl),
      congrArg (fun t : ℝ => t*r) (sq_sqrt hl)]
  have v : r^2*(sqrt l+1)^2≤(1+r)^2*(1+r*l) := by
    nlinarith only [mul_le_mul_of_nonneg_left q hr,mul_nonneg a.le b.le]
  nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (sqrt l-1))]

def persistenceCellRatio (v x : E) := exp (inner ℝ v x-‖v‖^2/2)

theorem persistenceCellRatio_moments (v : E) :
    let γ := stdGaussian E
    let l := persistenceCellRatio v
    Integrable l γ ∧ (∫ x,l x ∂γ)=1 ∧ Integrable (fun x => (sqrt (l x)-1)^2) γ ∧
      (∫ x,(sqrt (l x)-1)^2 ∂γ)=2*(1-exp (-‖v‖^2/8)) := by
  intro γ l
  have ac := physicalGaussianShift_ac v
  have ae := physicalGaussianShift_sqrt v
  have root : sqrtDensity (physicalGaussianShift v) γ=ᵐ[γ] fun x => sqrt (l x) := by
    filter_upwards [ae] with x hx
    simpa only [l,persistenceCellRatio,←exp_half,γ] using hx
  have d : (fun x => (sqrtDensity (physicalGaussianShift v) γ x)^2)=ᵐ[γ] l := by
    filter_upwards [root] with x hx
    rw [hx,sq_sqrt (show 0≤l x from (exp_pos _).le)]
  have intd := (memLp_sqrtDensity (physicalGaussianShift v) γ).integrable_sq
  have mass := integral_sq_sqrtDensity (physicalGaussianShift v) γ ac
  rw [integral_congr_ae d] at mass
  have root0 := physicalGaussianShift_sqrt (0:E)
  have cell := physicalGaussianShift_hellinger v (0:E)
  rw [squaredHellinger_eq_integral _ _ γ ac (physicalGaussianShift_ac 0)] at cell
  have e : (fun x => (sqrtDensity (physicalGaussianShift v) γ x-sqrtDensity (physicalGaussianShift (0:E)) γ x)^2)
      =ᵐ[γ] fun x => (sqrt (l x)-1)^2 := by
    filter_upwards [root,root0] with x a b
    rw [a];simp [γ,b]
  rw [integral_congr_ae e] at cell
  exact ⟨intd.congr d,by simpa using mass,(integrable_sq_sub_sqrtDensity _ _ γ).congr e,by simpa using cell⟩

theorem persistenceTri_gaussian_step {r : ℝ} (hr : 0≤r) (v : E) :
    (∫ x,persistenceTri (r*persistenceCellRatio v x) ∂stdGaussian E)≤
      persistenceTri r+4*(2*(1-exp (-‖v‖^2/8))) := by
  let l := persistenceCellRatio v
  obtain ⟨il,ml,ic,mc⟩ := persistenceCellRatio_moments v
  let c := (1-4/(1+r)^2)*r
  have ip : Integrable (fun x => persistenceTri (r*l x)) (stdGaussian E) := by
    apply ((integrable_const (1:ℝ)).add (il.const_mul r)).mono' ((show Measurable (fun x => persistenceTri (r*l x)) by unfold persistenceTri l persistenceCellRatio;fun_prop).aestronglyMeasurable)
    filter_upwards with x
    have h := persistenceTri_bounds (mul_nonneg hr (exp_pos _).le (b:=l x))
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans h.1)]
    exact h.2
  have ia : Integrable (fun x => c*(l x-1)) (stdGaussian E) := (il.sub (integrable_const (1:ℝ))).const_mul c
  have ib : Integrable (fun x => persistenceTri r+c*(l x-1)) (stdGaussian E) := (integrable_const _).add ia
  have b := integral_mono ip (((integrable_const (persistenceTri r)).add ia).add (ic.const_mul 4))
    (fun x => persistenceTri_update hr (exp_pos _).le (l:=l x))
  simp only [Pi.add_apply] at b
  change _≤∫ x,(persistenceTri r+c*(l x-1))+4*(sqrt (l x)-1)^2 ∂stdGaussian E at b
  rw [integral_add ib (ic.const_mul 4),integral_add (integrable_const (persistenceTri r)) ia,
    integral_const_mul,integral_const_mul,integral_sub il (integrable_const _)] at b
  simpa [l,ml,mc] using b

end SqrtDiffusion.November
