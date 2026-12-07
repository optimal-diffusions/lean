import SqrtDiffusion.November.PersistenceNumeratorPairEnergy

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem pair_kernel_bound {a x S : ℝ} (ha : 0≤a) (hx : |x|≤S) :
    x*(exp (a*x)-1)≤a*(x^2*exp (a*S)) := by
  have s0 := (abs_nonneg x).trans hx
  have em := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) ha)
  by_cases non : 0≤x
  · have h := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (a*x)) (exp_pos (a*x)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at h
    nlinarith only [mul_le_mul_of_nonneg_right h non,mul_le_mul_of_nonneg_left em (mul_nonneg ha (sq_nonneg x))]
  · have h := add_one_le_exp (a*x)
    have e1 := one_le_exp (mul_nonneg ha s0)
    nlinarith only [mul_le_mul_of_nonpos_right h (le_of_not_ge non),mul_le_mul_of_nonneg_left e1 (mul_nonneg ha (sq_nonneg x))]

/-- The dimension-free L² input to the Gaussian averaging argument. The
coefficient is proportional to the physical covariance energy, plus the
explicit absolute tail reserve. The numerator uses zero anchor offset. -/
theorem persistence_zero_numerator_second_moment (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {u a γ T K : ℝ} (x : E) (ha : 0≤a) (hg : 0<γ)
    (small : a≤γ/4) (cut : a*T≤1) (tail : 8*K≤γ*T) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    Integrable (fun t => exp (γ*‖U t‖^2)) ν →
    (∫ t,exp (γ*‖U t‖^2) ∂ν)≤exp K →
    (∫ g,‖persistenceTiltNumerator π₀ u a x (posteriorMean π₀ u x) g‖^2 ∂stdGaussian E)≤
      a*(exp 1*covarianceEnergy π₀ u x+16/γ^2) := by
  intro U ν ie em
  let X := fun z : E×E => ⟪U z.1,U z.2⟫_ℝ
  let S := fun z : E×E => ‖U z.1‖^2+‖U z.2‖^2
  let P := ν.prod ν
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have s0 z : 0≤S z := by dsimp [S];positivity
  have xs z : |X z|≤S z := (abs_real_inner_le_norm _ _).trans (by
    dsimp only [S];nlinarith only [sq_nonneg (‖U z.1‖-‖U z.2‖),sq_nonneg ‖U z.1‖,sq_nonneg ‖U z.2‖])
  have sq z : X z^2≤S z^2 := by rw [←sq_abs];exact (sq_le_sq₀ (abs_nonneg _) (s0 z)).mpr (xs z)
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have ix := window_inner_pair_integrable mU mU lp lp
  have ex : Integrable (fun z => exp (γ*S z)) P := by simpa only [S,mul_add,exp_add] using ie.mul_prod ie
  have mom : (∫ z,exp (γ*S z) ∂P)≤exp (2*K) := by
    dsimp only [P,S]
    simp_rw [mul_add,exp_add]
    rw [integral_prod_mul (fun t : E => exp (γ*‖U t‖^2)) (fun t : E => exp (γ*‖U t‖^2)),two_mul,exp_add]
    exact mul_le_mul em em (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le
  have w := window_weighted_pair_envelope P (fun z => X z^2) S (by dsimp [X];fun_prop)
    (by dsimp [S];fun_prop) hg ha small cut (show 2*K≤γ*T/4 by linarith) s0 (fun _ => sq_nonneg _)
    sq ix ex mom
  rw [persistence_numerator_energy_identity π₀ x ha hg small ie]
  have eq := window_posterior_pair_gram π₀ hπ u x
  change (∫ z,X z^2 ∂P)=covarianceEnergy π₀ u x at eq
  rw [←eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left w.2 ha)
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (w.1.const_mul a) ?_
  · filter_upwards with z
    change 0≤X z*(exp (a*X z)-1)
    rcases le_total 0 (X z) with pos|neg
    · exact mul_nonneg pos (sub_nonneg.mpr (one_le_exp (mul_nonneg ha pos)))
    · exact mul_nonneg_of_nonpos_of_nonpos neg (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha neg)))
  · exact ae_of_all _ fun z => pair_kernel_bound ha (xs z)

end SqrtDiffusion.November
