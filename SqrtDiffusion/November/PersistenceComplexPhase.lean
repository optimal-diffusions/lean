import SqrtDiffusion.November.PersistenceNetRetention
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Real Set SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November

/-- Split a complex exponential into its radial and unit-circle parts.
The angular square costs a first absolute moment. -/
theorem persistence_complex_phase (z : ℂ) :
    ‖Complex.exp z-1‖^2≤2*(exp (2*z.re)-1-2*z.re)+4*|z.im| := by
  let u := Complex.exp (Complex.I*(z.im:ℂ))
  have un : ‖u‖=1 := by dsimp [u];rw [mul_comm];exact Complex.norm_exp_ofReal_mul_I _
  have q1 : ‖u-1‖≤2 := by have hh := norm_sub_le u 1;rw [un,norm_one] at hh;linarith only [hh]
  have q2 : ‖u-1‖≤|z.im| := Real.norm_exp_I_mul_ofReal_sub_one_le
  have rad : Complex.exp z-1=((exp z.re:ℂ)-1)*u+(u-1) := by
    have eq : Complex.exp z=Complex.exp ((z.re:ℂ)+(z.im:ℂ)*Complex.I) := congrArg _ (Complex.re_add_im z).symm
    rw [Complex.exp_add,←Complex.ofReal_exp,mul_comm (z.im:ℂ)] at eq
    rw [eq];dsimp only [u];ring
  have bd := norm_add_le (((exp z.re:ℂ)-1)*u) (u-1)
  rw [←rad,norm_mul,un,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at bd
  simp only [Complex.ofReal_one] at bd
  have sq := pow_le_pow_left₀ (norm_nonneg _) bd 2
  have base := Real.add_one_le_exp z.re
  have exp2 : exp (2*z.re)=exp z.re^2 := by rw [two_mul,exp_add,pow_two]
  rw [exp2]
  nlinarith only [sq,sq_nonneg (|exp z.re-1|-‖u-1‖),sq_abs (exp z.re-1),
    mul_le_mul q1 q2 (norm_nonneg _) (by norm_num : (0:ℝ)≤2),base]

/-- Exponential interpolation around the normalized moment. -/
theorem persistence_radial_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V X : Ω→ℝ} (mX : Measurable X) {p ℓ : ℝ} (hp : 2≤p)
    (leVX : ∀ x, X x≤V x) (intV : Integrable (fun x => exp (p*V x)) ν)
    (cap : (∫ x,exp (p*V x) ∂ν)≤exp ℓ) :
    Integrable (fun x => exp (2*X x)) ν ∧ (∫ x,exp (2*X x) ∂ν)≤exp (2*ℓ/p) := by
  let α := 2/p
  have pp : 0<p := by linarith
  have h0 : 0≤α := by dsimp [α];positivity
  have h1 : α≤1 := (div_le_one pp).mpr hp
  let G := fun x => exp (2*ℓ/p)*((1-α)+α*(exp (-ℓ)*exp (p*V x)))
  have ig : Integrable G ν :=
    (((integrable_const _).add ((intV.const_mul _).const_mul _)).const_mul _)
  have point x : exp (2*X x)≤G x := by
    have cv := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (p*V x-ℓ)) (sub_nonneg.mpr h1) h0 (show 1-α+α=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at cv
    have eq : 2*V x=2*ℓ/p+α*(p*V x-ℓ) := by dsimp [α];field_simp;ring
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (leVX x) (by norm_num : (0:ℝ)≤2))).trans
    rw [eq,exp_add];apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rwa [sub_eq_add_neg,exp_add,mul_comm (exp (p*V x))] at cv
  have iX : Integrable (fun x => exp (2*X x)) ν := ig.mono' (by fun_prop) (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (exp_pos _).le] using point x)
  refine ⟨iX,(integral_mono iX ig point).trans ?_⟩
  dsimp only [G]
  rw [integral_const_mul,integral_add (integrable_const _) ((intV.const_mul _).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
  apply mul_le_of_le_one_right (exp_pos _).le
  have h : exp (-ℓ)*(∫ x,exp (p*V x) ∂ν)≤1 := by
    simpa [←exp_add] using mul_le_mul_of_nonneg_left cap (exp_pos (-ℓ)).le
  linarith only [mul_le_mul_of_nonneg_left h h0]

/-- The centered real part and the retained absolute-phase likelihood
give a dimension-free L2 estimate for the complex density numerator. -/
theorem persistence_complex_weight_l2 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (B : Ω→ℂ) (mB : Measurable B) (iX : Integrable (fun x => (B x).re) ν)
    (iY : Integrable (fun x => (B x).im) ν) (center : (∫ x,(B x).re ∂ν)=0)
    {p ℓ : ℝ} (hp : 2≤p) :
    let V := fun x => (B x).re+|(B x).im|
    Integrable (fun x => exp (p*V x)) ν → (∫ x, exp (p*V x) ∂ν)≤exp ℓ →
    Integrable (fun x => ‖Complex.exp (B x)-1‖^2) ν ∧
    (∫ x,‖Complex.exp (B x)-1‖^2 ∂ν)≤2*(exp (2*ℓ/p)-1)+4*(ℓ/p) := by
  intro V iV cap
  let X := fun x => (B x).re
  let Y := fun x => |(B x).im|
  have iy : Integrable Y ν := iY.abs
  have iv : Integrable V ν := iX.add iy
  have j := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    (iv.const_mul p) iV
  have h := exp_le_exp.mp (j.trans cap)
  rw [integral_const_mul] at h
  change p*(∫ x,X x+Y x ∂ν)≤ℓ at h
  rw [integral_add iX iy,center,zero_add] at h
  have ey : (∫ x,Y x ∂ν)≤ℓ/p := (le_div_iff₀ (by linarith : 0<p)).mpr (by linarith only [h])
  obtain ⟨ix2,ex2⟩ := persistence_radial_moment ν (X:=X) (by dsimp [X];fun_prop) hp
    (fun x => show X x≤V x from le_add_of_nonneg_right (abs_nonneg _)) iV cap
  let f := fun x => 2*(exp (2*X x)-1-2*X x)+4*Y x
  have iff' : Integrable f ν := ((((ix2.sub (integrable_const _)).sub (iX.const_mul _)).const_mul _).add (iy.const_mul _))
  have point x : ‖Complex.exp (B x)-1‖^2≤f x := persistence_complex_phase (B x)
  have ii : Integrable (fun x => ‖Complex.exp (B x)-1‖^2) ν := iff'.mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact point x)
  refine ⟨ii,(integral_mono ii iff' point).trans ?_⟩
  dsimp only [f]
  have i1 : Integrable (fun x => exp (2*X x)-1) ν := ix2.sub (integrable_const _)
  have i2 : Integrable (fun x => 2*X x) ν := iX.const_mul _
  have i3 : Integrable (fun x => exp (2*X x)-1-2*X x) ν := i1.sub i2
  rw [integral_add (i3.const_mul 2) (iy.const_mul 4),integral_const_mul,integral_const_mul,
    integral_sub i1 i2,integral_sub ix2 (integrable_const (1:ℝ)),integral_const,probReal_univ,
    one_smul,integral_const_mul]
  change (∫ x,X x ∂ν)=0 at center
  rw [center]
  linarith only [ex2,ey]
end SqrtDiffusion.November
