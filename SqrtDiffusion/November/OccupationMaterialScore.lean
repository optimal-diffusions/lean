import SqrtDiffusion.November.OccupationPotentialGradient
import SqrtDiffusion.Channel.PosteriorCurveDerivative

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_material_polynomial {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] {Z : ℝ → E} {u : ℝ} (hz : HasDerivAt Z (posteriorMean π₀ u (Z u)) u)
    (f : E → B) (hf : Continuous f) (K : ℝ) (hk : 0≤K) (n : ℕ) (hb : ∀ x, ‖f x‖≤K*‖x‖^n)
    (mf : MemLp f 2 (posterior π₀ u (Z u))) :
    HasDerivAt (fun t ↦ ∫ x, f x ∂posterior π₀ t (Z t))
      (∫ x, posteriorTimeScore π₀ u (Z u) x • f x ∂posterior π₀ u (Z u)) u := by
  let z := Z u
  let ν := posterior π₀ u z
  let H := operatorTrace (posteriorCovariance π₀ u z)
  let ζ := posteriorTimeScore π₀ u z
  let Bx := fun x ↦ ⟪z-exp u • x,exp u • x-posteriorMean π₀ u z⟫_ℝ
  have form x : Bx x=ζ x-H := by
    let m := posteriorMean π₀ u z
    have eq : z-exp u • x=(z-m)-(exp u • x-m) := by abel
    dsimp only [Bx,ζ,posteriorTimeScore,posteriorFluctuation,H]
    rw [eq,inner_sub_left,real_inner_self_eq_norm_sq];ring
  have mz : MemLp ζ 2 ν := memLp_posteriorTimeScore π₀ u z
  have isf : Integrable (fun x ↦ ζ x • f x) ν := (mz.smul mf : MemLp _ 1 ν).integrable le_rfl
  have ez : (∫ x, ζ x ∂ν)=0 := integral_posteriorTimeScore π₀ u z
  have mb : (∫ x, Bx x ∂ν)=-H := by
    simp_rw [form];rw [integral_sub (mz.integrable (by norm_num)) (integrable_const H),ez];simp
  have row : (∫ x, Bx x • f x ∂ν)=(∫ x, ζ x • f x ∂ν)-H • ∫ x, f x ∂ν := by
    simp_rw [form,sub_smul]
    rw [integral_sub (f := fun x ↦ ζ x • f x) (g := fun x ↦ H • f x) isf ((mf.integrable (by norm_num)).smul H),integral_smul]
  have d := hasDerivAt_posteriorPolynomialIntegral_along_curve π₀ hz hf K hk n hb
  change HasDerivAt _ ((∫ x, Bx x • f x ∂ν)-(∫ x, Bx x ∂ν) • ∫ x, f x ∂ν) u at d
  rw [mb,row,neg_smul] at d
  simpa only [sub_neg_eq_add,sub_add_cancel] using d

theorem occupation_material_mean (π₀ : Measure E) [IsProbabilityMeasure π₀] {Z : ℝ → E} {u : ℝ}
    (hz : HasDerivAt Z (posteriorMean π₀ u (Z u)) u) :
    HasDerivAt (fun t ↦ posteriorMean π₀ t (Z t)) (posteriorMean π₀ u (Z u)+posteriorSteinVector π₀ u (Z u)) u := by
  let z := Z u
  let ν := posterior π₀ u z
  let m := posteriorMean π₀ u z
  let ζ := posteriorTimeScore π₀ u z
  let U := posteriorFluctuation π₀ u z
  have mz : MemLp ζ 2 ν := memLp_posteriorTimeScore π₀ u z
  have mx : MemLp (id : E → E) 2 ν := memLp_posterior_nat π₀ u z 2
  have ds := occupation_material_polynomial π₀ hz id continuous_id 1 (by norm_num) 1 (by intro x;simp) mx
  have d := (hasDerivAt_exp u).smul ds
  have ms : ∀ t, exp t • (∫ x, id x ∂posterior π₀ t (Z t))=posteriorMean π₀ t (Z t) := fun t ↦ (posteriorMean_eq_smul_integral π₀ t (Z t)).symm
  have yz : exp u • (∫ x, ζ x • id x ∂ν)=posteriorSteinVector π₀ u z := by
    rw [← integral_smul]
    have p x : exp u • (ζ x • id x)=ζ x • U x+ζ x • m := by
      rw [←smul_add]; dsimp only [U,posteriorFluctuation,m,id_eq];rw [sub_add_cancel,smul_comm]
    simp_rw [p]
    have mU : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u z 2
    have iu : Integrable (fun x ↦ ζ x • U x) ν := (mz.smul mU : MemLp _ 1 ν).integrable le_rfl
    rw [integral_add iu ((mz.integrable (by norm_num)).smul_const m),integral_smul_const,show (∫ x, ζ x ∂ν)=0 from integral_posteriorTimeScore π₀ u z,zero_smul,add_zero]
    rfl
  change HasDerivAt (fun t ↦ exp t • ∫ x, id x ∂posterior π₀ t (Z t))
    (exp u • (∫ x, ζ x • id x ∂ν)+exp u • (∫ x, id x ∂ν)) u at d
  have mu : exp u • (∫ x, id x ∂ν)=posteriorMean π₀ u (Z u) := ms u
  simpa only [ms,yz,mu,add_comm] using d

end SqrtDiffusion.November
