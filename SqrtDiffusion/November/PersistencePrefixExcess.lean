import SqrtDiffusion.November.PersistenceExcessFubini
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Old centered signal is affordable in the current weighted source at
every elapsed time before the centered velocity exits. -/
theorem persistence_old_fluctuation_budget (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s u : ℝ) (hu : 0≤u) (z y x : E) {V : ℝ}
    (vel : ‖posteriorMean π₀ (s+u) y-exp u • posteriorMean π₀ s z‖≤V) :
    1+‖posteriorFluctuation π₀ s z x‖^2≤2*(1+V^2+‖posteriorFluctuation π₀ (s+u) y x‖^2) := by
  let U := posteriorFluctuation π₀ s z x
  let W := posteriorFluctuation π₀ (s+u) y x
  let a := posteriorMean π₀ (s+u) y-exp u • posteriorMean π₀ s z
  have eq : exp u • U=W+a := by dsimp [U,W,a,posteriorFluctuation];rw [exp_add,smul_sub,smul_smul,mul_comm];abel
  have mid := (norm_add_le W a).trans (add_le_add le_rfl vel)
  rw [←eq,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at mid
  have m : ‖U‖≤‖W‖+V := (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp hu)).trans mid
  change 1+‖U‖^2≤2*(1+V^2+‖W‖^2)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) m 2,sq_nonneg (V-‖W‖)]

/-- On every retained real prefix, mass plus the old centered second
moment of the exact posterior excess is at most twice the time charge. -/
theorem persistence_prefix_excess_budget (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s v cut V : ℝ) (hv : 0≤v) (Z : ℝ→E) (mZ : Measurable Z) (z : E)
    (vel : ∀ u∈Ioc 0 v,‖posteriorMean π₀ (s+u) (Z u)-exp u • posteriorMean π₀ s z‖≤V) :
    let ρ := fun u x => exp (posteriorLogDensity π₀ (s+u) (Z u) x)
    let R := fun u x => max (persistenceFlowScore π₀ (s+u) (Z u) x-cut) 0
    let e := fun x => exp (cut*v)*(∫ u in 0..v,ρ u x*R u x)
    let ξ := π₀.withDensity (fun x => ENNReal.ofReal (e x))
    (∫⁻ x,ENNReal.ofReal (1+‖posteriorFluctuation π₀ s z x‖^2) ∂ξ)≤
      ENNReal.ofReal (exp (cut*v))*(2*∫⁻ u in Ioc 0 v,persistenceExcessSource π₀ (s+u) V cut (Z u)) := by
  intro ρ R e ξ
  let U := posteriorFluctuation π₀ s z
  let B := fun x => ENNReal.ofReal (1+‖U x‖^2)
  have mU : Measurable U := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have mB : Measurable B := by dsimp only [B];fun_prop
  have bound := persistence_excess_test π₀ s v cut hv Z mZ B mB
  apply bound.trans
  apply mul_le_mul_right
  rw [←lintegral_const_mul' 2 _ (by norm_num)]
  apply setLIntegral_mono' measurableSet_Ioc
  intro u hu
  change (∫⁻ x,ENNReal.ofReal (R u x)*B x ∂posterior π₀ (s+u) (Z u))≤2*persistenceExcessSource π₀ (s+u) V cut (Z u)
  dsimp only [persistenceExcessSource];rw [←lintegral_const_mul' 2 _ (by norm_num)]
  apply lintegral_mono;intro x
  dsimp only [B,U,R]
  let a := max (persistenceFlowScore π₀ (s+u) (Z u) x-cut) 0
  let U0 := posteriorFluctuation π₀ s z x
  let Wu := 1+V^2+‖posteriorFluctuation π₀ (s+u) (Z u) x‖^2
  change ENNReal.ofReal a*ENNReal.ofReal (1+‖U0‖^2)≤2*ENNReal.ofReal (Wu*a)
  rw [←ENNReal.ofReal_mul (show 0≤a from le_max_right _ _)]
  calc
    _ ≤ ENNReal.ofReal (2*(Wu*a)) := ENNReal.ofReal_le_ofReal (calc
      _ ≤ a*(2*Wu) := mul_le_mul_of_nonneg_left (persistence_old_fluctuation_budget π₀ s u hu.1.le z (Z u) x (vel u hu)) (le_max_right _ _)
      _ = _ := by ring)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];norm_num
end SqrtDiffusion.November
