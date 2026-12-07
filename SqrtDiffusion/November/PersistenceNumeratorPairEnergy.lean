import SqrtDiffusion.November.PersistenceRegularResidual

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The raw vector pair, before Gaussian integration, is a true Bochner
inner-product integral. -/
theorem persistence_mean_pair {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (V : Ω → E) (mV : Measurable V) (iv : Integrable V ν) :
    (∫ z : Ω×Ω,⟪V z.1,V z.2⟫_ℝ ∂ν.prod ν)=‖∫ t,V t ∂ν‖^2 := by
  have i : Integrable (fun z : Ω×Ω => ⟪V z.1,V z.2⟫_ℝ) (ν.prod ν) :=
    (iv.norm.mul_prod iv.norm).mono' (by fun_prop) (ae_of_all _ fun z => abs_real_inner_le_norm _ _)
  rw [integral_prod _ i]
  calc
    _ = ∫ y,⟪∫ t,V t ∂ν,V y⟫_ℝ ∂ν := integral_congr_ae (ae_of_all _ (fun y =>
      (integral_inner (𝕜:=ℝ) iv (V y)).trans (real_inner_comm _ _)))
    _ = _ := (integral_inner (𝕜:=ℝ) iv _).trans (real_inner_self_eq_norm_sq _)

/-- Gaussian integration of the signed numerator squared. The additive
linear term X vanishes by centering, before taking any absolute values. -/
theorem persistence_numerator_energy_identity (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u a γ : ℝ} (x : E) (ha : 0≤a) (hg : 0<γ) (small : a≤γ/4) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    let N := persistenceTiltNumerator π₀ u a x (posteriorMean π₀ u x)
    let X := fun z : E×E => ⟪U z.1,U z.2⟫_ℝ
    Integrable (fun t => exp (γ*‖U t‖^2)) ν →
    (∫ g,‖N g‖^2 ∂stdGaussian E)=∫ z,X z*(exp (a*X z)-1) ∂ν.prod ν := by
  intro U ν N X ie
  let G := stdGaussian E
  let P := ν.prod ν
  let S := fun z : E×E => ‖U z.1‖^2+‖U z.2‖^2
  let W := fun (g t : E) => exp (windowTilt a 0 g (U t))
  let B := fun (z : (E×E)×E) => X z.1*(W z.2 z.1.1*W z.2 z.1.2)
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have mX : Measurable X := by dsimp only [X];fun_prop
  have mb : Measurable B := by dsimp only [B,W,windowTilt];fun_prop
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have pr (g t : E) : 0≤W g t := (exp_pos _).le
  have row z : Integrable (fun g => B (z,g)) G ∧ (∫ g,B (z,g) ∂G)=X z*exp (a*X z) ∧
      (∫ g,‖B (z,g)‖ ∂G)=|X z| * exp (a*X z) := by
    obtain ⟨ir,er⟩ := persistence_likelihood_pair a ha (0:E) (U z.1) (U z.2)
    simp only [inner_zero_left,mul_zero,add_zero] at er
    refine ⟨ir.const_mul (X z),?_,?_⟩
    · dsimp only [B];rw [integral_const_mul];exact congrArg (X z * ·) er
    · simp only [B,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pr _ _)]
      rw [integral_const_mul];exact congrArg (|X z| * ·) er
  have ex : Integrable (fun z => exp (γ*S z)) P := by
    simpa only [S,mul_add,exp_add] using ie.mul_prod ie
  have xs z : |X z|≤S z := (abs_real_inner_le_norm _ _).trans (by
    dsimp only [S];nlinarith only [sq_nonneg (‖U z.1‖-‖U z.2‖),sq_nonneg ‖U z.1‖,sq_nonneg ‖U z.2‖])
  have ip : Integrable B (P.prod G) := by
    apply (integrable_prod_iff mb.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun z => (row z).1),?_⟩
    apply (ex.const_mul (2/γ)).mono' mb.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with z
    rw [(row z).2.2,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
    have s0 : 0≤S z := by dsimp [S];positivity
    have l : |X z|≤(2/γ)*exp (γ*S z/2) := by
      apply (xs z).trans
      rw [div_mul_eq_mul_div,le_div_iff₀ hg]
      linarith [add_one_le_exp (γ*S z/2)]
    apply (mul_le_mul_of_nonneg_right l (exp_pos _).le).trans
    change _≤(2/γ)*exp (γ*S z)
    rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (xs z)) ha,
      mul_le_mul_of_nonneg_right small s0,mul_nonneg hg.le s0]
  have col g : (∫ z,B (z,g) ∂P)=‖N g‖^2 := by
    let V := fun t => W g t • U t
    have mv : Measurable V := by dsimp [V,W,windowTilt];fun_prop
    have iv : Integrable V ν := ((lp.integrable one_le_two).norm.const_mul (exp (‖g‖^2/2))).mono'
      mv.aestronglyMeasurable (ae_of_all _ fun t => by
        rw [norm_smul,Real.norm_of_nonneg (pr _ _)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply exp_le_exp.mpr
        simp only [windowTilt,inner_zero_left,mul_zero,add_zero]
        nlinarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm (U t) g) (sqrt_nonneg a),
          sq_nonneg (sqrt a*‖U t‖-‖g‖),congrArg (·*‖U t‖^2) (sq_sqrt ha)])
    have same z : B (z,g)=⟪V z.1,V z.2⟫_ℝ := by
      simp only [B,V,X,inner_smul_left,conj_trivial,real_inner_smul_right];ring
    simp_rw [same]
    rw [persistence_mean_pair ν V mv iv]
    simp only [N,persistenceTiltNumerator,sub_self,V,U,W,ν]
  have ix : Integrable X P := ((lp.integrable one_le_two).norm.mul_prod (lp.integrable one_le_two).norm).mono'
    mX.aestronglyMeasurable (ae_of_all _ fun z => abs_real_inner_le_norm _ _)
  have zero : (∫ z,X z ∂P)=0 := by
    rw [show (∫ z,X z ∂P)=‖∫ t,U t ∂ν‖^2 from persistence_mean_pair ν U mU (lp.integrable one_le_two),
      integral_posteriorFluctuation π₀ u x,norm_zero];norm_num
  have raw : Integrable (fun z => X z*exp (a*X z)) P := ip.integral_prod_left.congr (ae_of_all _ (fun z => (row z).2.1))
  simp_rw [mul_sub,mul_one]
  rw [integral_sub raw ix,zero,sub_zero]
  calc
    _ = ∫ g,(∫ z,B (z,g) ∂P) ∂G := integral_congr_ae (ae_of_all _ fun g => (col g).symm)
    _ = ∫ z,(∫ g,B (z,g) ∂G) ∂P := (integral_prod_symm B ip).symm.trans (integral_prod B ip)
    _ = _ := integral_congr_ae (ae_of_all _ fun z => (row z).2.1)

end SqrtDiffusion.November
