import SqrtDiffusion.November.OccupationMaterialScore

open MeasureTheory ProbabilityTheory Real
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_material_signal_square (π₀ : Measure E) [IsProbabilityMeasure π₀] {Z : ℝ → E} {u : ℝ}
    (hz : HasDerivAt Z (posteriorMean π₀ u (Z u)) u) :
    let S := fun t ↦ ∫ x, ‖exp t • x‖^2 ∂posterior π₀ t (Z t)
    HasDerivAt S (2*S u+∫ x, posteriorTimeScore π₀ u (Z u) x*‖exp u • x‖^2 ∂posterior π₀ u (Z u)) u := by
  intro S
  let ν := posterior π₀ u (Z u)
  let ζ := posteriorTimeScore π₀ u (Z u)
  let f := fun x : E ↦ ‖x‖^2
  let J := fun t ↦ ∫ x, f x ∂posterior π₀ t (Z t)
  have mf : MemLp f 2 ν := by
    apply (memLp_two_iff_integrable_sq (by dsimp [f];fun_prop)).mpr
    simpa only [f,←pow_mul] using integrable_norm_pow_posterior π₀ u (Z u) 4
  have ds := occupation_material_polynomial π₀ hz f (continuous_norm.pow 2) 1 (by norm_num) 2
    (fun x ↦ by simp [f]) mf
  have rep t : S t=(exp t)^2*J t := by
    dsimp only [S,J,f]
    simp_rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow,integral_const_mul]
  have eq : (∫ x, ζ x*‖exp u • x‖^2 ∂ν)=(exp u)^2*∫ x, ζ x • f x ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f,norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow,smul_eq_mul];ring
  have der := ((hasDerivAt_exp u).pow 2).mul ds
  rw [funext rep]
  convert der using 1
  change 2*((exp u)^2*J u)+(∫ x, ζ x*‖exp u • x‖^2 ∂ν)=_
  rw [eq]
  dsimp only [J,ν,ζ,Pi.pow_apply];ring

private theorem integral_score_parts {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f g j l : Ω → ℝ) (c : ℝ)
    (if' : Integrable f ν) (ig : Integrable g ν) (ij : Integrable j ν) (il : Integrable l ν) :
    (∫ x, (f x-j x)+2*g x+c*l x ∂ν)=(∫ x, f x ∂ν)-(∫ x, j x ∂ν)+2*(∫ x, g x ∂ν)+c*(∫ x, l x ∂ν) := by
  have i1 := if'.sub ij
  have i2 := ig.const_mul 2
  rw [integral_add (f := fun x ↦ (f x-j x)+2*g x) (g := fun x ↦ c*l x) (i1.add i2) (il.const_mul c),
    integral_add (f := fun x ↦ f x-j x) (g := fun x ↦ 2*g x) i1 i2,
    integral_sub if' ij,integral_const_mul 2 g,integral_const_mul c l]

theorem occupation_score_signal_square (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) :
    let ν := posterior π₀ u z
    let ζ := posteriorTimeScore π₀ u z
    let m := posteriorMean π₀ u z
    let A := posteriorSteinVector π₀ u z
    (∫ x, ζ x*‖exp u • x‖^2 ∂ν)=⟪z-m,A⟫_ℝ-posteriorFisherInformation π₀ u z+2*⟪m,A⟫_ℝ := by
  intro ν ζ m A
  let U := posteriorFluctuation π₀ u z
  let r := z-m
  let H := operatorTrace (posteriorCovariance π₀ u z)
  have mζ : MemLp ζ 2 ν := memLp_posteriorTimeScore π₀ u z
  have mU : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u z 2
  let L := fun v : E ↦ fun x ↦ ⟪v,U x⟫_ℝ*ζ x
  have il v : Integrable (L v) ν := (((mU.const_inner v).mul mζ : MemLp _ 1 ν)).integrable le_rfl
  have ea v : (∫ x, L v x ∂ν)=⟪v,A⟫_ℝ := posteriorSteinCoordinate_eq_inner π₀ u z v
  have iz := mζ.integrable (by norm_num : (1:ENNReal)≤2)
  let c := H+‖m‖^2
  have eq x : ζ x*‖exp u • x‖^2 = (L r x-(ζ x)^2)+2*L m x+c*ζ x := by
    have ex : exp u • x=U x+m := by simp [U,m,posteriorFluctuation]
    have defz : ζ x=⟪r,U x⟫_ℝ-(‖U x‖^2-H) := rfl
    rw [ex,norm_add_sq_real,real_inner_comm m (U x)]
    dsimp only [L,c]
    have hh : ζ x*ζ x=(⟪r,U x⟫_ℝ-(‖U x‖^2-H))*ζ x := congrArg (fun w : ℝ ↦ w*ζ x) defz
    linarith only [hh]
  have ez : (∫ x, ζ x ∂ν)=0 := integral_posteriorTimeScore π₀ u z
  calc
    _ = ∫ x, (L r x-ζ x^2)+2*L m x+c*ζ x ∂ν := integral_congr_ae (ae_of_all ν eq)
    _ = _ := by
      have all := integral_score_parts ν (L r) (L m) (fun x ↦ ζ x^2) ζ c (il r) (il m) mζ.integrable_sq iz
      exact all.trans (by rw [ea r,ea m,ez,mul_zero,add_zero];rfl)

theorem occupation_material_trace (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    {Z : ℝ → E} {u : ℝ} (hz : HasDerivAt Z (posteriorMean π₀ u (Z u)) u) :
    let m := posteriorMean π₀ u (Z u)
    let H := fun t ↦ operatorTrace (posteriorCovariance π₀ t (Z t))
    HasDerivAt H (2*H u+⟪Z u-m,posteriorSteinVector π₀ u (Z u)⟫_ℝ-posteriorFisherInformation π₀ u (Z u)) u := by
  intro m H
  have d := (occupation_material_signal_square π₀ hz).sub (occupation_material_mean π₀ hz).norm_sq
  have rep t := trace_posteriorCovariance π₀ h₂ t (Z t)
  change HasDerivAt (fun t ↦ (∫ x, ‖exp t • x‖^2 ∂posterior π₀ t (Z t))-‖posteriorMean π₀ t (Z t)‖^2) _ u at d
  simp_rw [←rep] at d
  convert d using 1
  rw [show H u=_ from rep u,occupation_score_signal_square]
  simp only [inner_add_right,real_inner_self_eq_norm_sq,m]
  ring

end SqrtDiffusion.November
