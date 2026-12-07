import SqrtDiffusion.Corrector.NovemberRadialClip
import SqrtDiffusion.Corrector.NovemberClippedWeakTilt
import SqrtDiffusion.Corrector.NovemberPhysicalCappedHellinger
import SqrtDiffusion.Corrector.NovemberClippedHellinger

/-! Source exact-score clipping comparison through the actual affine
reference weak law. This consumes the Gaussian overflow expectation,
not stopped-law existence or no-hit agreement hypotheses. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {h : ℝ}

def driftPlus (b g : ℝ → E → E) (u : ℝ) (y : E) : E := b u y+g u y

def clipField (R : ℝ) (g : ℝ → E → E) (u : ℝ) (y : E) : E := radialClip R (g u y)

def exactClippingOverflow (η R : ℝ) (b g : ℝ → E → E) (w : VectorPath 0 h ι) : ℝ :=
  (1/η)*pathDriftEnergyReal (driftPlus b g) (driftPlus b (clipField R g)) w

theorem exactClippingOverflow_eq (hh : 0 ≤ h) (η R : ℝ) (hR : 0 ≤ R) (b g : ℝ → E → E)
    (w : VectorPath 0 h ι) :
    exactClippingOverflow η R b g w =
      (1/η)*∫ u in Icc 0 h,
        (max (‖g u (forcingExtension hh w u)‖-R) 0)^2 := by
  unfold exactClippingOverflow pathDriftEnergyReal
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change ‖intervalZero (fun (t : Icc 0 h) p => driftPlus b g t (p t) -
    driftPlus b (clipField R g) t (p t)) u w‖^2 =
    (max (‖g u (forcingExtension hh w u)‖-R) 0)^2
  rw [forcingExtension_of_mem _ _ hu]
  simp only [intervalZero,hu,dite_true,driftPlus,clipField,add_sub_add_left_eq_sub,
    norm_sub_radialClip hR]

theorem exactClippingOverflow_measurable {η R : ℝ} (b g : ℝ → E → E)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2)) :
    Measurable (exactClippingOverflow (h := h) η R b g) := by
  have hp : Measurable (fun p : Icc 0 h × E => driftPlus b g p.1 p.2) := hb.add hg
  have hr : Measurable (fun p : Icc 0 h × E => driftPlus b (clipField R g) p.1 p.2) :=
    hb.add (measurable_radialClip measurable_const hg)
  unfold exactClippingOverflow
  have he := funext (pathDriftEnergyReal_intervalDriftExtension (h := h)
    (driftPlus b g) (driftPlus b (clipField R g)))
  simp only [← he]
  exact measurable_const.mul
    (measurable_pathDriftEnergyReal _ _ (measurable_intervalDriftExtension _ hp)
      (measurable_intervalDriftExtension _ hr))

section Compare

variable {ΩG ΩP ΩR : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩP] [MeasurableSpace ΩR]
variable {η : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {FG : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩG)}
variable {FP : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩP)}
variable {FR : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩR)}
variable {μG : Measure ΩG} {μP : Measure ΩP} {μR : Measure ΩR}
variable {BG ZG : ΩG → VectorPath 0 h ι} {BP ZP : ΩP → VectorPath 0 h ι}
variable {BR ZR : ΩR → VectorPath 0 h ι}

set_option maxHeartbeats 2200000 in
theorem exactClipped_overflow_hellinger
    (hη : 0 < η) (R : ℝ) (hR : 0 ≤ R)
    (b g : ℝ → E → E)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hg : Measurable (fun p : Icc 0 h × E => g p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (hpLocal : IsLocallyBoundedDrift h (driftPlus b g))
    (hG : IsWeakAdditiveSolution hh η x b FG μG BG ZG)
    (hP : IsWeakAdditiveSolution hh η x (driftPlus b g) FP μP BP ZP)
    (hC : IsWeakAdditiveSolution hh η x (driftPlus b (clipField R g)) FR μR BR ZR)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold ρ)
    (hInt : Integrable (exactClippingOverflow η R b g) (μG.map ZG)) :
    let _ : IsProbabilityMeasure μG := hG.brownian.probability
    let _ : IsProbabilityMeasure μP := hP.brownian.probability
    let _ : IsProbabilityMeasure μR := hC.brownian.probability
    squaredHellinger (μP.map ZP) (μR.map ZR) ≤
      (9/4)*Real.exp 1*(∫ w, exactClippingOverflow η R b g w ∂μG.map ZG)+(9/2)*ρ := by
  let : IsProbabilityMeasure μG := hG.brownian.probability
  let : IsProbabilityMeasure μP := hP.brownian.probability
  let : IsProbabilityMeasure μR := hC.brownian.probability
  let a := exactClippingOverflow (h := h) η R b g
  let loss := SqrtDiffusion.Corrector.NovemberClipped.cappedOverflow a
  have hA := exactClippingOverflow_measurable (η := η) (R := R) b g hb hg
  have ha0 (w : VectorPath 0 h ι) : 0 ≤ a w :=
    mul_nonneg (by positivity) (pathDriftEnergyReal_nonneg _ _ w)
  have hl : Measurable loss := measurable_const.min (hA.div_const 2)
  have hl0 (w : VectorPath 0 h ι) : 0 ≤ loss w :=
    le_min zero_le_one (div_nonneg (ha0 w) (by norm_num))
  have hl1 (w : VectorPath 0 h ι) : loss w ≤ 1 := min_le_left _ _
  have hi {μ : Measure (VectorPath 0 h ι)} [IsProbabilityMeasure μ] : Integrable loss μ := by
    refine (integrable_const (1:ℝ)).mono' hl.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hl0 w)]
    exact hl1 w
  have hf : Measurable (fun p : Icc 0 h × E => clipField R g p.1 p.2) :=
    measurable_radialClip measurable_const hg
  have hbound (t : Icc 0 h) (y : E) : ‖clipField R g t y‖ ≤ R :=
    norm_radialClip_le hR _
  have hBL := weakClipped_path_bounded_loss hη hG hb hbLocal (clipField R g) hf
    R hR hbound hC hρ hρ1 hcap (fun w => ENNReal.ofReal (loss w)) hl.ennreal_ofReal
    (fun w => by simpa using ENNReal.ofReal_le_ofReal (hl1 w))
  have hBZ : (∫ w, loss w ∂μR.map ZR) ≤
      Real.exp 1*(∫ w, loss w ∂μG.map ZG)+ρ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hl0),
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hl0),
      ← ENNReal.ofReal_mul (Real.exp_nonneg 1),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg 1) (integral_nonneg hl0)) hρ.le] at hBL
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (Real.exp_nonneg 1) (integral_nonneg hl0)) hρ.le)).mp hBL
  have hS := weakSolutions_capped_hellinger (f := driftPlus b (clipField R g))
    (g := driftPlus b g) hη (hb.add hf) (hb.add hg)
    (locallyBounded_add_bounded hbLocal (clipField R g) R hR hbound) hpLocal hC hP
  have henergy (w : VectorPath 0 h ι) :
      (1/(2*η))*pathDriftEnergyReal (driftPlus b g) (driftPlus b (clipField R g)) w = a w/2 := by
    unfold a exactClippingOverflow
    ring
  dsimp only at hS
  simp_rw [henergy] at hS
  rw [squaredHellinger_comm] at hS
  exact SqrtDiffusion.Corrector.NovemberClipped.clipped_to_exact_from_gaussian
    (μG.map ZG) (μP.map ZP) (μR.map ZR) a hA ha0 hInt hBZ hS

end Compare
end SqrtDiffusion.Corrector.November
