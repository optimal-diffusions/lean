import SqrtDiffusion.November.PersistenceIntrinsicJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- The two persistence failures cost at most two accuracy units on the
literal rounded grid. The absolute factor in the confidence inequality
includes the fine-grid ceiling and the full two-time numerical coefficient. -/
theorem persistence_grid_confidence {L₀ C ch d U B ξ : ℝ}
    (h₀ : 1≤L₀) (hC : 5≤C) (chp : 0<ch) (hd : 0≤d) (u0 : 0≤U)
    (hB : 0≤B) (hu : U≤B*L₀) (dim : d≤exp L₀)
    (target : exp (-2*L₀)≤ξ^2) (horizon : exp (-(4*U))≤ξ^2)
    (cal : log (52*(2*B*C/ch+1))≤C-5) (J : ℕ) :
    let p := C*L₀
    let N := ⌈U*(d+L₀)/(4*(ch/(4*p)))⌉₊
    ((N-N/cells J:ℕ):ℝ)*(2*((2+6*(exp 1+1))*exp (-p)))+exp (-(4*U))≤2*ξ^2 := by
  intro p N
  have cp : 0<C := by linarith
  have lp : 0<L₀ := by linarith
  have pp : 0<p := mul_pos cp lp
  let x := exp L₀
  have xl : L₀≤x := by linarith only [add_one_le_exp L₀]
  have x1 : 1≤x := one_le_exp lp.le
  have up : U≤B*x := hu.trans (mul_le_mul_of_nonneg_left xl hB)
  have dp : d+L₀≤2*x := by linarith only [dim,xl]
  have px : p≤C*x := mul_le_mul_of_nonneg_left xl cp.le
  have num := mul_le_mul (mul_le_mul up dp (by positivity : 0≤d+L₀) (by positivity : 0≤B*x))
    px pp.le (by positivity)
  have eq : U*(d+L₀)/(4*(ch/(4*p)))=U*(d+L₀)*p/ch := by field_simp
  have ceil := Nat.ceil_lt_add_one (by positivity : 0≤U*(d+L₀)/(4*(ch/(4*p))))
  change (N:ℝ)<_ at ceil
  rw [eq] at ceil
  have xcube : x^3=exp (3*L₀) := by dsimp [x];rw [←exp_nat_mul];norm_num
  have xc : 1≤x^3 := one_le_pow₀ x1
  have nup : (N:ℝ)≤(2*B*C/ch+1)*exp (3*L₀) := by
    refine ceil.le.trans ?_
    rw [←xcube,add_mul,one_mul]
    exact add_le_add ((div_le_div_of_nonneg_right num chp.le).trans_eq (by ring)) xc
  have cpos : 0<52*(2*B*C/ch+1) := by positivity
  have cc := (log_le_iff_le_exp cpos).mp
    (cal.trans (le_mul_of_one_le_right (by linarith : 0≤C-5) h₀))
  have coef : 2*(2+6*(exp 1+1))≤(52:ℝ) := by linarith only [exp_one_lt_three]
  have ncut : ((N-N/cells J:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N (N/cells J)
  have fail : ((N-N/cells J:ℕ):ℝ)*(2*((2+6*(exp 1+1))*exp (-p)))≤exp (-2*L₀) := calc
    _ ≤ ((2*B*C/ch+1)*exp (3*L₀))*(52*exp (-p)) :=
      mul_le_mul (ncut.trans nup) (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right coef (exp_pos _).le)
        (by positivity) (by positivity)
    _ = (52*(2*B*C/ch+1))*(exp (3*L₀)*exp (-p)) := by ring
    _ ≤ exp ((C-5)*L₀)*(exp (3*L₀)*exp (-p)) := mul_le_mul_of_nonneg_right cc (by positivity)
    _ = _ := by rw [←exp_add,←exp_add];congr 1;dsimp only [p];ring
  linarith only [fail,target,horizon]

/-- With T≥ξ⁻² and δ≤1 the occupation failure on the November clock
is at most ξ⁴, hence at most ξ². -/
theorem persistence_horizon_failure {δ T ξ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hT : 0<T) (hξ : 0<ξ) (hξ1 : ξ≤1) (start : 1≤T*ξ^2) :
    exp (-(4*(log (T/δ)/2)))≤ξ^2 := by
  have q : δ/T≤ξ^2 := (div_le_iff₀ hT).mpr (by linarith only [start,hδ1,mul_comm T (ξ^2)])
  have id : exp (-(4*(log (T/δ)/2)))=(δ/T)^2 := by
    rw [show -(4*(log (T/δ)/2))= -(log (T/δ)+log (T/δ)) by ring,exp_neg,exp_add,exp_log (div_pos hT hδ)]
    field_simp
  rw [id]
  have v : ξ^2≤1 := by nlinarith only [mul_nonneg hξ.le (sub_nonneg.mpr hξ1),hξ1]
  exact (pow_le_pow_left₀ (by positivity) q 2).trans (by nlinarith only [mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr v)])

end SqrtDiffusion.November
