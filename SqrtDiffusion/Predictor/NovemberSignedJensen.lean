import SqrtDiffusion.Predictor.NovemberSignedPicardMap
import SqrtDiffusion.Posterior.GaussianTiltQuotient
import Mathlib.Analysis.Convex.Integral

/-! Centering the perturbation produces the two signed divergence fluxes.
A posterior Jensen step and the two squares avoid a trace-sized residual. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem square_integral_exp_le (f : Ω → ℝ)
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (h2 : Integrable (fun x => Real.exp (2*f x)) μ) :
    (∫ x, Real.exp (f x) ∂μ)^2 ≤ ∫ x, Real.exp (2*f x) ∂μ := by
  let g := fun x => Real.exp (f x)
  have h₂ : Integrable (fun x => (g x)^2) μ := by
    unfold g
    simp_rw [← Real.exp_nat_mul]
    simpa only [Nat.cast_ofNat] using h2
  have h := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (f := g)
    (continuous_pow 2).continuousOn isClosed_Ici (ae_of_all _ fun x => Real.exp_nonneg _) hf h₂
  simpa only [g, Function.comp_apply, ← Real.exp_nat_mul, Nat.cast_ofNat] using h

/-- The centered last term in the likelihood is removed by Jensen. The
product of first moments is bounded by the arithmetic mean of the two
second moments. -/
theorem integral_centeredExp_le_fluxSquares (a v : Ω → ℝ) (p : ℝ)
    (ha : Integrable a μ) (hv : Integrable v μ) (hm : (∫ x, a x ∂μ) = 0)
    (hPlus : Integrable (fun x => Real.exp (p*(a x+v x))) μ)
    (hMinus : Integrable (fun x => Real.exp (p*(a x-v x))) μ)
    (h2Plus : Integrable (fun x => Real.exp (2*p*(a x+v x))) μ)
    (h2Minus : Integrable (fun x => Real.exp (2*p*(a x-v x))) μ) :
    (∫ x, Real.exp (p*(a x-v x+(∫ y, v y ∂μ))) ∂μ) ≤
      ((∫ x, Real.exp (2*p*(a x+v x)) ∂μ)+
        (∫ x, Real.exp (2*p*(a x-v x)) ∂μ))/2 := by
  let m := ∫ x, v x ∂μ
  let f (x : Ω) := p*(a x+v x)
  let g (x : Ω) := p*(a x-v x)
  let u := ∫ x, Real.exp (f x) ∂μ
  let w := ∫ x, Real.exp (g x) ∂μ
  have hfi : Integrable f μ := (ha.add hv).const_mul p
  have hFm : (∫ x, f x ∂μ) = p*m := by
    unfold f m
    rw [integral_const_mul,integral_add ha hv,hm,zero_add]
  have hJ := exp_integral_le_integral_exp_real f hfi hPlus
  rw [hFm] at hJ
  have hEq (x : Ω) : Real.exp (p*(a x-v x+m)) = Real.exp (p*m)*Real.exp (g x) := by
    rw [← Real.exp_add]
    congr 1
    unfold g
    ring
  have hSqF : Integrable (fun x => Real.exp (2*f x)) μ := by
    unfold f
    simpa only [← mul_assoc] using h2Plus
  have hSqG : Integrable (fun x => Real.exp (2*g x)) μ := by
    unfold g
    simpa only [← mul_assoc] using h2Minus
  have hU := square_integral_exp_le f hPlus hSqF
  have hW := square_integral_exp_le g hMinus hSqG
  change (∫ x, Real.exp (p*(a x-v x+m)) ∂μ) ≤ _
  simp_rw [hEq]
  rw [integral_const_mul]
  change Real.exp (p*m)*w ≤ _
  calc
    _ ≤ u*w := mul_le_mul_of_nonneg_right hJ (integral_nonneg fun _ => Real.exp_nonneg _)
    _ ≤ (u^2+w^2)/2 := by nlinarith only [sq_nonneg (u-w)]
    _ ≤ _ := by
      have hu : u^2 ≤ ∫ x, Real.exp (2*p*(a x+v x)) ∂μ := by
        simpa only [f,mul_assoc] using hU
      have hw : w^2 ≤ ∫ x, Real.exp (2*p*(a x-v x)) ∂μ := by
        simpa only [g,mul_assoc] using hW
      linarith only [hu,hw]

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def signedComplexValue (σ : ℝ) (c : ℂ) : ℝ := c.re + σ*c.im

/-- The signed centered likelihood with the exact Gaussian quadratic
coefficient and the actual projected displacement. -/
theorem signed_centeredLikelihood_eq_flux (s : ℝ) (z x : E) (t : ℂ) (Δ : CF) (σ : ℝ) :
    let a := signedComplexValue σ (Complex.exp t-1)
    let b := signedComplexValue σ ((Complex.exp t-1)^2)/2
    let d := picardSignedPart σ (Complex.exp t • Δ)
    let U := Channel.posteriorFluctuation prior s z x
    let w := z-Real.exp s • x
    let tr := Matrix.trace (channelCovarianceMatrix prior s z)
    signedComplexValue σ (centeredLikelihood prior s z (t,Δ) x) =
      a*(⟪w,U⟫+tr)+⟪d,U⟫+b*(tr-‖U‖^2) := by
  dsimp only
  let c := Complex.exp t
  let U := Channel.posteriorFluctuation prior s z x
  let m := Channel.posteriorMean prior s z
  let w := z-Real.exp s • x
  have hr : z-m = w+U := by dsimp [w,U,Channel.posteriorFluctuation,m]; abel
  have hd : signedComplexValue σ (complexBilinearRealDot (c • Δ) U) =
      ⟪picardSignedPart σ (c • Δ),U⟫ := by
    unfold signedComplexValue complexBilinearRealDot picardSignedPart
    simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,sub_zero]
    rw [Finset.mul_sum,← Finset.sum_add_distrib,EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change ((c • Δ) i).re * U i + σ*(((c • Δ) i).im * U i) =
      U i*star (((c • Δ) i).re+σ*((c • Δ) i).im)
    rw [star_trivial]
    ring
  rw [centeredLikelihood_eq_source,hr]
  simp only [inner_add_left,← complexBilinearRealDot_smul]
  have hadd (x y : ℂ) : signedComplexValue σ (x+y) =
      signedComplexValue σ x+signedComplexValue σ y := by
    simp only [signedComplexValue,Complex.add_re,Complex.add_im]; ring
  have hsub (x y : ℂ) : signedComplexValue σ (x-y) =
      signedComplexValue σ x-signedComplexValue σ y := by
    simp only [signedComplexValue,Complex.sub_re,Complex.sub_im]; ring
  have hmul (x : ℂ) (y : ℝ) : signedComplexValue σ (x*(y:ℂ)) = signedComplexValue σ x*y := by
    simp only [signedComplexValue,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,zero_add]; ring
  have hsq : (c^2-1)/2 = (c-1)+(c-1)^2/2 := by ring
  have hdiv (u : ℂ) : signedComplexValue σ (u/2) = signedComplexValue σ u/2 := by
    rw [show (2:ℂ) = (↑(2:ℝ):ℂ) by norm_num,div_eq_mul_inv,← Complex.ofReal_inv,hmul]
    ring
  rw [hsub,hadd,hmul,hd,hmul]
  rw [show Channel.posteriorFluctuation prior s z x = U from rfl,real_inner_self_eq_norm_sq]
  change signedComplexValue σ (c-1)*(⟪w,U⟫+‖U‖^2) +
    ⟪picardSignedPart σ (c • Δ),U⟫ -
    signedComplexValue σ ((c^2-1)/2)*(‖U‖^2-Matrix.trace (channelCovarianceMatrix prior s z)) = _
  rw [hsq,hadd,hdiv]
  ring

end SqrtDiffusion.Predictor.NovemberCausal
