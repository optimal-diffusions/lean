import SqrtDiffusion.Predictor.NovemberFluxDisintegration

/-! Recover the actual large-p exponential score from the four transported
fluxes, on the nominal pre-test restricted start law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def fluxMoment (s : ℝ) (t : ℂ) (σ β p : ℝ) (n : ℕ) (z : E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (2*p*signedPicardFlux prior s t σ β n z x))
    ∂Channel.posterior prior s z

theorem measurable_fluxMoment (s : ℝ) (t : ℂ) (σ β p : ℝ) (n : ℕ) :
    Measurable (fluxMoment prior s t σ β p n) := by
  have hm := (measurable_signedPicardFlux_joint prior s t σ β n).comp measurable_swap
  exact (Real.continuous_exp.measurable.comp (hm.const_mul (2*p))).ennreal_ofReal.lintegral_kernel_prod_right'

private theorem integrable_exp_of_lintegral_finite
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f) (hTop : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) < ∞) :
    Integrable (fun x => Real.exp (f x)) μ :=
  ⟨(Real.continuous_exp.measurable.comp hf).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).mpr hTop⟩

private theorem integrable_first_of_second_exp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f)
    (h : Integrable (fun x => Real.exp (2*f x)) μ) :
    Integrable (fun x => Real.exp (f x)) μ := by
  refine ((integrable_const (1:ℝ)).add h).mono'
    (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖Real.exp (f x)‖ ≤ 1+Real.exp (2*f x)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),show Real.exp (2*f x) = (Real.exp (f x))^2 by
    rw [two_mul,Real.exp_add,pow_two]]
  nlinarith only [sq_nonneg (Real.exp (f x)-1)]

private theorem measurable_signedPicardFlux_at (s : ℝ) (t : ℂ) (σ β : ℝ)
    (n : ℕ) (z : E) : Measurable (signedPicardFlux prior s t σ β n z) := by
  have hU := measurable_channelComplexTilt_signal prior s z
  unfold signedPicardFlux
  fun_prop

set_option maxHeartbeats 1600000 in
/-- Pointwise at a start whose four flux moments are finite, the actual
exponential log potential is at most half their sum. -/
theorem exp_picardStartScore_le_four_fluxMoments (s p : ℝ) (n : ℕ) (t : ℂ) (z : E)
    (hFin : ∀ σ ∈ ({-1,1}:Set ℝ), ∀ β ∈ ({-1,1}:Set ℝ),
      fluxMoment prior s t σ β p n z < ∞) :
    ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z)) ≤
      ((fluxMoment prior s t 1 1 p n z+fluxMoment prior s t 1 (-1) p n z)+
        (fluxMoment prior s t (-1) 1 p n z+fluxMoment prior s t (-1) (-1) p n z))/2 := by
  let μ := Channel.posterior prior s z
  let D := centeredPicardIterate prior s z n t
  let V := centeredLikelihood prior s z (t,D)
  let U (σ β : ℝ) (x : E) := signedPicardFlux prior s t σ β n z x
  let F (σ : ℝ) (x : E) := Real.exp (p*signedComplexValue σ (V x))
  have hI (σ : ℝ) (hσ : σ ∈ ({-1,1}:Set ℝ)) (β : ℝ) (hβ : β ∈ ({-1,1}:Set ℝ)) :
      Integrable (fun x => Real.exp (p*U σ β x)) μ ∧
      Integrable (fun x => Real.exp (2*p*U σ β x)) μ := by
    have hm : Measurable (U σ β) :=
      measurable_signedPicardFlux_at prior s t σ β n z
    have h : Integrable (fun x => Real.exp (2*p*U σ β x)) μ :=
      integrable_exp_of_lintegral_finite μ (hm.const_mul (2*p)) (hFin σ hσ β hβ)
    refine ⟨integrable_first_of_second_exp μ (hm.const_mul p) ?_,h⟩
    simpa only [mul_assoc] using h
  have hPlus := integrable_exp_signedPicardLikelihood_le_fluxes prior s t 1 p n z (hI 1 (by simp))
  have hMinus := integrable_exp_signedPicardLikelihood_le_fluxes prior s t (-1) p n z (hI (-1) (by simp))
  let G (x : E) := Real.exp (centeredPotentialIntegrand prior s z (t,D) p x)
  have hPoint (x : E) : G x ≤ F 1 x+F (-1) x := by
    by_cases hx : 0 ≤ (V x).im
    · have he : G x = F 1 x := by
        unfold G F centeredPotentialIntegrand signedComplexValue
        change Real.exp (p*((V x).re+|(V x).im|)) = _
        rw [abs_of_nonneg hx,one_mul]
      rw [he]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · have he : G x = F (-1) x := by
        unfold G F centeredPotentialIntegrand signedComplexValue
        change Real.exp (p*((V x).re+|(V x).im|)) = _
        rw [abs_of_nonpos (le_of_not_ge hx),neg_one_mul]
      rw [he]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hG : Integrable G μ := (hPlus.1.add hMinus.1).mono'
    (Real.continuous_exp.measurable.comp
      (centeredPotentialIntegrand_measurable prior s z (t,D) p)).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hPoint x)
  have hGG : Real.exp (picardStartScore prior s p n t z) = ∫ x, G x ∂μ := by
    change Real.exp (Real.log (∫ x, G x ∂μ)) = _
    exact Real.exp_log (integral_exp_pos hG)
  have hPlusI : Integrable (F 1) μ := hPlus.1
  have hMinusI : Integrable (F (-1)) μ := hMinus.1
  have hBound := integral_mono hG (hPlusI.add hMinusI) hPoint
  have hadd : (∫ x, (F 1+F (-1)) x ∂μ) =
      (∫ x, F 1 x ∂μ)+(∫ x, F (-1) x ∂μ) := integral_add hPlusI hMinusI
  rw [hadd] at hBound
  have hReal :
      (∫ x, G x ∂μ) ≤
        (((∫ x, Real.exp (2*p*U 1 1 x) ∂μ)+(∫ x, Real.exp (2*p*U 1 (-1) x) ∂μ))+
          ((∫ x, Real.exp (2*p*U (-1) 1 x) ∂μ)+(∫ x, Real.exp (2*p*U (-1) (-1) x) ∂μ)))/2 := by
    exact hBound.trans ((add_le_add hPlus.2 hMinus.2).trans_eq (by ring))
  have hExp (σ β : ℝ) : 0 ≤ ∫ x, Real.exp (2*p*U σ β x) ∂μ :=
    integral_nonneg fun _ => Real.exp_nonneg _
  rw [hGG]
  apply (ENNReal.ofReal_le_ofReal hReal).trans_eq
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_add
    (add_nonneg (hExp 1 1) (hExp 1 (-1))) (add_nonneg (hExp (-1) 1) (hExp (-1) (-1))),
     ENNReal.ofReal_add (hExp 1 1) (hExp 1 (-1)),
     ENNReal.ofReal_add (hExp (-1) 1) (hExp (-1) (-1))]
  have hEq (σ β : ℝ) (hσ : σ ∈ ({-1,1}:Set ℝ)) (hβ : β ∈ ({-1,1}:Set ℝ)) :
      ENNReal.ofReal (∫ x, Real.exp (2*p*U σ β x) ∂μ) =
        fluxMoment prior s t σ β p n z :=
    ofReal_integral_eq_lintegral_ofReal (hI σ hσ β hβ).2
      (ae_of_all _ fun _ => Real.exp_nonneg _)
  rw [hEq 1 1 (by simp) (by simp),hEq 1 (-1) (by simp) (by simp),
    hEq (-1) 1 (by simp) (by simp),hEq (-1) (-1) (by simp) (by simp)]
  norm_num

/-- Four finite transported flux moments imply the fixed-time score bound
on the same pre-test start law. Conditional a.e. finiteness is obtained by
Tonelli, not separately assumed at every start. -/
theorem lintegral_picardStartScore_le_of_fluxMoments (s p : ℝ) (n : ℕ) (t : ℂ)
    (R : Set E) (C : ℝ≥0∞) (hC : C < ∞)
    (hFlux : ∀ σ ∈ ({-1,1}:Set ℝ), ∀ β ∈ ({-1,1}:Set ℝ),
      (∫⁻ z in R, fluxMoment prior s t σ β p n z ∂Channel.outputLaw prior s) ≤ C) :
    (∫⁻ z in R, ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z))
      ∂Channel.outputLaw prior s) ≤ 2*C := by
  let μ := (Channel.outputLaw prior s).restrict R
  let U (σ β : ℝ) := fluxMoment prior s t σ β p n
  have ha (σ β : ℝ) (hσ : σ ∈ ({-1,1}:Set ℝ)) (hβ : β ∈ ({-1,1}:Set ℝ)) :
      ∀ᵐ z ∂μ, U σ β z < ∞ :=
    ae_lt_top (measurable_fluxMoment prior s t σ β p n)
      (ne_of_lt ((hFlux σ hσ β hβ).trans_lt hC))
  have hBoth : ∀ᵐ z ∂μ,
      ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z)) ≤
        ((U 1 1 z+U 1 (-1) z)+(U (-1) 1 z+U (-1) (-1) z))/2 := by
    filter_upwards [ha 1 1 (by simp) (by simp),ha 1 (-1) (by simp) (by simp),
      ha (-1) 1 (by simp) (by simp),ha (-1) (-1) (by simp) (by simp)] with z hpp hpm hmp hmm
    apply exp_picardStartScore_le_four_fluxMoments
    intro σ hσ β hβ
    simp only [mem_insert_iff,mem_singleton_iff] at hσ hβ
    rcases hσ with rfl|rfl <;> rcases hβ with rfl|rfl <;> assumption
  refine (lintegral_mono_ae hBoth).trans ?_
  have hm : ∀ σ β, Measurable (U σ β) := fun σ β => measurable_fluxMoment prior s t σ β p n
  let W : E → ℝ≥0∞ := (U 1 1+U 1 (-1))+(U (-1) 1+U (-1) (-1))
  have hW : Measurable W := ((hm 1 1).add (hm 1 (-1))).add ((hm (-1) 1).add (hm (-1) (-1)))
  simp_rw [ENNReal.div_eq_inv_mul]
  change (∫⁻ x, (2:ℝ≥0∞)⁻¹*W x ∂μ) ≤ _
  rw [lintegral_const_mul _ hW]
  have hSum :
      (∫⁻ x, W x ∂μ) = ((∫⁻ x, U 1 1 x ∂μ)+(∫⁻ x, U 1 (-1) x ∂μ))+
        ((∫⁻ x, U (-1) 1 x ∂μ)+(∫⁻ x, U (-1) (-1) x ∂μ)) := by
    unfold W
    rw [show (∫⁻ x, (U 1 1+U 1 (-1)+(U (-1) 1+U (-1) (-1))) x ∂μ) =
      (∫⁻ x, (U 1 1+U 1 (-1)) x ∂μ)+(∫⁻ x, (U (-1) 1+U (-1) (-1)) x ∂μ) from
      lintegral_add_left ((hm 1 1).add (hm 1 (-1))) (U (-1) 1+U (-1) (-1))]
    rw [show (∫⁻ x, (U 1 1+U 1 (-1)) x ∂μ) = _ from lintegral_add_left (hm 1 1) (U 1 (-1)),
      show (∫⁻ x, (U (-1) 1+U (-1) (-1)) x ∂μ) = _ from lintegral_add_left (hm (-1) 1) (U (-1) (-1))]
  rw [hSum]
  calc
    _ ≤ (2:ℝ≥0∞)⁻¹*((C+C)+(C+C)) := by
      have h := add_le_add
        (add_le_add (hFlux 1 (by simp) 1 (by simp)) (hFlux 1 (by simp) (-1) (by simp)))
        (add_le_add (hFlux (-1) (by simp) 1 (by simp)) (hFlux (-1) (by simp) (-1) (by simp)))
      gcongr
    _ = _ := by
      rw [← two_mul C,← two_mul (2*C),← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),one_mul]

end SqrtDiffusion.Predictor.NovemberCausal
