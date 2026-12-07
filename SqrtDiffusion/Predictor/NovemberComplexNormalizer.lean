import SqrtDiffusion.Predictor.NovemberComplexExpControl
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import SqrtDiffusion.Posterior.NormalizedTilt

/-! The signed moment controls the actual complex normalizer, giving the
nonzero denominator used by the retained Picard construction. -/

open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

set_option maxHeartbeats 1350000 in
theorem complex_normalizer_of_signed_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℂ) (hB : Measurable B)
    (hp : Integrable (fun x => (B x).re+(B x).im) μ)
    (hm : Integrable (fun x => (B x).re-(B x).im) μ)
    (hzp : (∫ x, (B x).re+(B x).im ∂μ) = 0)
    (hzm : (∫ x, (B x).re-(B x).im ∂μ) = 0)
    (hEp : Integrable (fun x => Real.exp (4*((B x).re+(B x).im))) μ)
    (hEm : Integrable (fun x => Real.exp (4*((B x).re-(B x).im))) μ)
    {D : ℝ}
    (hpBd : (∫ x, Real.exp (4*((B x).re+(B x).im)) ∂μ) ≤ D)
    (hmBd : (∫ x, Real.exp (4*((B x).re-(B x).im)) ∂μ) ≤ D) :
    let R := (2+2*Real.exp 2)*(2*D-2)
    Integrable (fun x => Complex.exp (B x)) μ ∧
    MemLp (fun x => Complex.exp (B x)-1) 2 μ ∧
    (∫ x, ‖Complex.exp (B x)-1‖^2 ∂μ) ≤ R ∧
    ‖(∫ x, Complex.exp (B x) ∂μ)-1‖^2 ≤ R := by
  let C := 2+2*Real.exp 2
  let v := fun x => Complex.exp (B x)-1
  let p := fun x => (B x).re+(B x).im
  let m := fun x => (B x).re-(B x).im
  let f := fun x => C*((Real.exp (4*p x)-1-4*p x)+(Real.exp (4*m x)-1-4*m x))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hZp : Integrable (fun x => 4*p x) μ := hp.const_mul 4
  have hZm : Integrable (fun x => 4*m x) μ := hm.const_mul 4
  have hFp : Integrable (fun x => Real.exp (4*p x)-1-4*p x) μ :=
    (hEp.sub (integrable_const 1)).sub hZp
  have hFm : Integrable (fun x => Real.exp (4*m x)-1-4*m x) μ :=
    (hEm.sub (integrable_const 1)).sub hZm
  have hf : Integrable f μ := (hFp.add hFm).const_mul C
  have hv : Measurable v := (Complex.continuous_exp.measurable.comp hB).sub measurable_const
  have hS : ∀ x, ‖v x‖^2 ≤ f x := fun x => complex_exp_sub_one_sq_le_signed (B x)
  have hv2 : Integrable (fun x => ‖v x‖^2) μ :=
    hf.mono' (hv.norm.pow_const 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS x)
  have hOne (q : Ω → ℝ) (hq : Integrable q μ) (h0 : (∫ x, q x ∂μ)=0)
      (he : Integrable (fun x => Real.exp (4*q x)) μ) :
      (∫ x, Real.exp (4*q x)-1-4*q x ∂μ) = (∫ x, Real.exp (4*q x) ∂μ)-1 := by
    calc
      _ = (∫ x, Real.exp (4*q x)-1 ∂μ) - ∫ x, 4*q x ∂μ := by
        simpa only [Pi.sub_apply] using integral_sub (he.sub (integrable_const 1)) (hq.const_mul 4)
      _ = _ := by
        rw [integral_sub he (integrable_const 1),integral_const_mul,h0]
        simp
  have hFn : (∫ x, f x ∂μ) ≤ C*(2*D-2) := by
    unfold f
    rw [integral_const_mul,integral_add hFp hFm,hOne p hp hzp hEp,hOne m hm hzm hEm]
    apply mul_le_mul_of_nonneg_left _ hC
    change (∫ x, Real.exp (4*((B x).re+(B x).im)) ∂μ)-1+
      ((∫ x, Real.exp (4*((B x).re-(B x).im)) ∂μ)-1) ≤ 2*D-2
    linarith only [hpBd,hmBd]
  have hv2bd := (integral_mono hv2 hf hS).trans hFn
  have hvi : Integrable v μ :=
    ((integrable_const (1:ℝ)).add hv2).mono' hv.aestronglyMeasurable
      (.of_forall fun x => by
        change ‖v x‖ ≤ 1+‖v x‖^2
        nlinarith [sq_nonneg (‖v x‖-1/2)])
  have hvi' : Integrable (fun x => Complex.exp (B x)) μ := by
    have hviadd := hvi.add (integrable_const (1:ℂ))
    change Integrable (fun x => v x+(1:ℂ)) μ at hviadd
    simpa only [v,sub_add_cancel] using hviadd
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuousOn_pow 2) isClosed_Ici
    (.of_forall fun x => show ‖v x‖ ∈ Ici (0:ℝ) from norm_nonneg _) hvi.norm hv2
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (μ := μ) v) 2
  have hLp : MemLp v 2 μ := by
    apply (integrable_norm_rpow_iff hv.aestronglyMeasurable (by norm_num) (by norm_num)).mp
    simpa using hv2
  refine ⟨hvi',hLp,hv2bd,?_⟩
  have he : (∫ x, v x ∂μ) = (∫ x, Complex.exp (B x) ∂μ)-1 := by
    unfold v
    rw [integral_sub hvi' (integrable_const 1),integral_const]
    simp
  rw [← he]
  exact h0.trans (hJ.trans hv2bd)

set_option maxHeartbeats 1100000 in
theorem fourth_exp_moment_of_large_exp_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*X x)) μ)
    (hBd : (∫ x, Real.exp (p*X x) ∂μ) ≤ Real.exp ℓ) :
    Integrable (fun x => Real.exp (4*X x)) μ ∧
    (∫ x, Real.exp (4*X x) ∂μ) ≤ Real.exp (4*ℓ/p) := by
  let A := fun x => Real.exp (p*X x)
  let q := 4/p
  have hp' : 0 < p := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_iff₀ hp').mpr (by simpa only [one_mul] using hp)
  have hm : Measurable A := Real.continuous_exp.measurable.comp (hX.const_mul p)
  have hEq (x : Ω) : A x ^ q = Real.exp (4*X x) := by
    dsimp [A,q]
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hI : Integrable (fun x => A x ^ q) μ := by
    apply (integrable_norm_rpow_of_le hm.aestronglyMeasurable hq (by norm_num) hq1 ?_).congr
    · exact .of_forall fun x => by
        change ‖A x‖^q = A x^q
        rw [Real.norm_of_nonneg (show 0 ≤ A x from Real.exp_nonneg _)]
    · have hAn : ∀ x, ‖A x‖ = A x := fun x =>
        Real.norm_of_nonneg (show 0 ≤ A x from Real.exp_nonneg _)
      simp_rw [hAn,Real.rpow_one]
      exact hE
  have hJ := (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (.of_forall fun x => show A x ∈ Ici (0:ℝ) from Real.exp_nonneg _) hE hI
  simp_rw [hEq] at hI hJ
  refine ⟨hI,hJ.trans ?_⟩
  calc
    _ ≤ (Real.exp ℓ)^q := Real.rpow_le_rpow (integral_nonneg fun _ => Real.exp_nonneg _) hBd hq
    _ = _ := by rw [← Real.exp_mul]; congr 1; dsimp [q]; ring

set_option maxHeartbeats 1800000 in
theorem complex_normalizer_of_potential
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℂ) (hB : Measurable B)
    (hplus : Integrable (fun x => (B x).re+(B x).im) μ)
    (hminus : Integrable (fun x => (B x).re-(B x).im) μ)
    (hplus0 : (∫ x, (B x).re+(B x).im ∂μ) = 0)
    (hminus0 : (∫ x, (B x).re-(B x).im ∂μ) = 0)
    {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((B x).re+|(B x).im|))) μ)
    (hBd : (∫ x, Real.exp (p*((B x).re+|(B x).im|)) ∂μ) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    Integrable (fun x => Complex.exp (B x)) μ ∧
    (∫ x, ‖Complex.exp (B x)-1‖^2 ∂μ) ≤ (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ∧
    (3/4:ℝ) ≤ ‖∫ x, Complex.exp (B x) ∂μ‖ ∧
    (∫ x, ‖SqrtDiffusion.Posterior.normalizedDensity μ (fun y => Complex.exp (B y)) x-1‖^2 ∂μ) ≤
      4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2)) := by
  have h4 (X : Ω → ℝ) (hm : Measurable X) (hX : ∀ x, X x ≤ (B x).re+|(B x).im|) :
      Integrable (fun x => Real.exp (4*X x)) μ ∧
      (∫ x, Real.exp (4*X x) ∂μ) ≤ Real.exp (4*ℓ/p) := by
    have hb (x : Ω) : Real.exp (p*X x) ≤ Real.exp (p*((B x).re+|(B x).im|)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hX x) (by linarith))
    have he : Integrable (fun x => Real.exp (p*X x)) μ :=
      hE.mono' ((Real.continuous_exp.measurable.comp (hm.const_mul p)).aestronglyMeasurable)
        (.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hb x)
    exact fourth_exp_moment_of_large_exp_moment μ X hm hp he
      ((integral_mono he hE hb).trans hBd)
  have hRe : Measurable (fun x => (B x).re) := Complex.continuous_re.measurable.comp hB
  have hIm : Measurable (fun x => (B x).im) := Complex.continuous_im.measurable.comp hB
  have hP := h4 _ (hRe.add hIm) fun x => add_le_add_right (le_abs_self _) _
  have hM := h4 _ (hRe.sub hIm) fun x => by
    change (B x).re-(B x).im ≤ (B x).re+|(B x).im|
    linarith [neg_le_abs (B x).im]
  have h := complex_normalizer_of_signed_moments μ B hB hplus hminus
    hplus0 hminus0 hP.1 hM.1 hP.2 hM.2
  have hEbd := h.2.2.1
  have hsqrt : Real.sqrt (∫ x, ‖Complex.exp (B x)-1‖^2 ∂μ) ≤ 1/2 := by
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    exact hEbd.trans (hSmall.trans (by norm_num))
  have hNormalized :=
    SqrtDiffusion.Posterior.integral_sq_norm_normalizedDensity_sub_one_le_four_of_sqrt h.2.1 hsqrt
  refine ⟨h.1,hEbd,?_,hNormalized.trans (mul_le_mul_of_nonneg_left hEbd (by norm_num))⟩
  have hs : ‖(∫ x, Complex.exp (B x) ∂μ)-1‖ ≤ (1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    exact h.2.2.2.trans (by norm_num at hSmall ⊢; exact hSmall)
  let Z := ∫ x, Complex.exp (B x) ∂μ
  have hDist := norm_sub_norm_le (1:ℂ) Z
  rw [norm_one,norm_sub_rev] at hDist
  change ‖Z-1‖ ≤ 1/4 at hs
  change 3/4 ≤ ‖Z‖
  linarith

end SqrtDiffusion.Predictor.NovemberCausal
