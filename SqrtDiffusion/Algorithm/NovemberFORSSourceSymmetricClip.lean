import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferCore
import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood

/-! The symmetric chi-square estimate behind the clipped true-score row in
CCDR (C.1, F.3). Both directions are needed: the forward moment controls
the requested divergence, while change of the increment law uses the
reverse moment. The exponent is allowed to be unbounded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem square_integral_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf0 : ∀ x, 0≤f x) (hf : Integrable f μ) (hff : Integrable (fun x=>(f x)^2) μ) :
    (∫ x,f x ∂μ)^2 ≤ ∫ x,(f x)^2 ∂μ :=
  (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (f:=f)
    (continuous_pow 2).continuousOn isClosed_Ici (.of_forall hf0) hf hff

set_option maxHeartbeats 600000 in
theorem tilt_symmetric_second_moment (Q : Measure Ω) [IsProbabilityMeasure Q]
    (h : Ω → ℝ) (hM : Measurable h) (hI : Integrable (fun x => Real.exp (4*|h x|)) Q) :
    let Z := ∫ x,Real.exp (h x) ∂Q
    let r := fun x => Real.exp (h x)/Z
    Integrable (fun x=>(r x)^2) Q ∧ Integrable (fun x=>(r x)⁻¹^2) (Q.tilted h) ∧
    (∫ x,(r x)^2 ∂Q) ≤ (∫ x,Real.exp (4*|h x|) ∂Q) ∧
    (∫ x,(r x)⁻¹^2 ∂Q.tilted h) ≤ (∫ x,Real.exp (4*|h x|) ∂Q) := by
  intro Z r
  let b := fun x => Real.exp |h x|
  let a := fun x => Real.exp (2*|h x|)
  let F := fun x => Real.exp (4*|h x|)
  have hi (f : Ω → ℝ) (hf : Measurable f) (h : ∀ x, 0≤f x) (hf' : ∀ x, f x≤F x) :
      Integrable f Q := hI.mono' hf.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (h x)]; exact hf' x)
  have hi' (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x,f x ≤ 4*|h x|) :
      Integrable (fun x=>Real.exp (f x)) Q :=
    hi _ hf.exp (fun _ => Real.exp_nonneg _) (fun x=>Real.exp_le_exp.mpr (hb x))
  have hmAbs : Measurable (fun x=>|h x|) := continuous_abs.measurable.comp hM
  have hbI : Integrable b Q := hi' _ hmAbs (fun x => by linarith only [abs_nonneg (h x)])
  have haI : Integrable a Q := hi' _ (measurable_const.mul hmAbs) (fun x => by linarith only [abs_nonneg (h x)])
  have hpi : Integrable (fun x=>Real.exp (h x)) Q := hi' _ hM (fun x => by linarith only [le_abs_self (h x),abs_nonneg (h x)])
  have hni : Integrable (fun x=>Real.exp (-(h x))) Q := hi' _ hM.neg (fun x=>by linarith only [neg_le_abs (h x),abs_nonneg (h x)])
  have hp2i : Integrable (fun x=>Real.exp (2*h x)) Q := hi' _ (measurable_const.mul hM)
    (fun x=>by linarith only [le_abs_self (h x),abs_nonneg (h x)])
  have heq (t : ℝ) : (Real.exp t)^2 = Real.exp (2*t) := by rw [pow_two,←Real.exp_add]; congr 1; ring
  have hba : (fun x=>(b x)^2)=a := by funext x; exact heq _
  have haF : (fun x=>(a x)^2)=F := by funext x; dsimp [a,F]; rw [heq]; congr 1; ring
  have hbi2 : Integrable (fun x=>(b x)^2) Q := hba.symm ▸ haI
  have hai2 : Integrable (fun x=>(a x)^2) Q := haF.symm ▸ hI
  let B := ∫ x,b x ∂Q
  let A := ∫ x,a x ∂Q
  let U := ∫ x,F x ∂Q
  let V := ∫ x,Real.exp (-(h x)) ∂Q
  have hB0 : 0≤B := integral_nonneg fun _=>Real.exp_nonneg _
  have hA0 : 0≤A := integral_nonneg fun _=>Real.exp_nonneg _
  have hB2 : B^2 ≤ A := by simpa only [hba,B,A] using square_integral_le Q b (fun _=>Real.exp_nonneg _) hbI hbi2
  have hA2 : A^2 ≤ U := by simpa only [haF,A,U] using square_integral_le Q a (fun _=>Real.exp_nonneg _) haI hai2
  have hZB : Z≤B := integral_mono hpi hbI (fun x=>Real.exp_le_exp.mpr (le_abs_self (h x)))
  have hVB : V≤B := integral_mono hni hbI (fun x=>Real.exp_le_exp.mpr (neg_le_abs (h x)))
  have hAU : A≤U := integral_mono haI hI fun x=>Real.exp_le_exp.mpr (by linarith only [abs_nonneg (h x)])
  have hhI : Integrable h Q := hI.mono' hM.aestronglyMeasurable (.of_forall fun x=>by
    rw [Real.norm_eq_abs]; linarith only [Real.add_one_le_exp (4*|h x|),abs_nonneg (h x)])
  have hJ := Posterior.exp_integral_le_integral_exp_real h hhI hpi
  have hJ' := Posterior.exp_integral_le_integral_exp_real (fun x=>-(h x)) hhI.neg hni
  rw [integral_neg,Real.exp_neg] at hJ'
  have hZ : 0<Z := (Real.exp_pos _).trans_le hJ
  have hZinv : Z⁻¹≤B := calc
    _ ≤ (Real.exp (∫ x,h x ∂Q))⁻¹ := inv_anti₀ (Real.exp_pos _) hJ
    _ ≤ V := hJ'
    _ ≤ B := hVB
  have hZA : Z⁻¹^2≤A := (pow_le_pow_left₀ (inv_nonneg.mpr hZ.le) hZinv 2).trans hB2
  have hpp : (∫ x,Real.exp (2*h x) ∂Q) ≤ A := integral_mono hp2i haI (fun x=>
    Real.exp_le_exp.mpr (by linarith only [le_abs_self (h x)]))
  have hfor : (fun x=>(r x)^2) = fun x => Real.exp (2*h x)*Z⁻¹^2 := by
    funext x; dsimp [r]; rw [div_eq_mul_inv,mul_pow,heq]
  let R := Q.tilted h
  have hrev (x : Ω) : (r x)*((r x)⁻¹^2) = Z*Real.exp (-h x) := by
    dsimp only [r]; rw [Real.exp_neg]; field_simp [hZ.ne',(Real.exp_pos (h x)).ne']
  have hrM : Measurable r := hM.exp.div_const _
  have hr0 (x : Ω) : 0≤r x := div_nonneg (Real.exp_nonneg _) hZ.le
  have hrevI : Integrable (fun x=>(r x)⁻¹^2) R :=
    (fors_integrable_withDensity_ofReal_iff Q hrM hr0 _).mpr (by simp_rw [hrev]; exact hni.const_mul Z)
  have hrevEq : (∫ x,(r x)⁻¹^2 ∂R) = Z*V := by
    rw [show R = Q.withDensity (fun x=>ENNReal.ofReal (r x)) by rfl,
      fors_integral_withDensity_ofReal Q hrM hr0]
    simp_rw [hrev]
    rw [integral_const_mul]
  have hforEq : (∫ x,(r x)^2 ∂Q) = (∫ x,Real.exp (2*h x) ∂Q)*Z⁻¹^2 := by rw [hfor,integral_mul_const]
  have hprod := mul_le_mul hpp hZA (sq_nonneg _) hA0
  have hprodR := mul_le_mul hZB hVB (integral_nonneg (μ:=Q) (fun x=>Real.exp_nonneg (-h x))) hB0
  refine ⟨hfor.symm ▸ (hp2i.mul_const _),hrevI,?_,?_⟩
  · rw [hforEq]; exact hprod.trans (by simpa only [pow_two] using hA2)
  · change (∫ x,(r x)⁻¹^2 ∂R) ≤ U
    rw [hrevEq]; exact hprodR.trans ((by simpa only [pow_two] using hB2 : B*B≤A).trans hAU)

end SqrtDiffusion.Simulation.CCDR
