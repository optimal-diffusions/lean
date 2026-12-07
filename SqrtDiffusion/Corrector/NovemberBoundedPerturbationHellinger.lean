import SqrtDiffusion.Corrector.NovemberClippedWeakTilt
import SqrtDiffusion.Corrector.NovemberFilteredReverseKL
import SqrtDiffusion.Probability.HellingerContraction

/-! Half-normalized-energy Hellinger comparison for actual bounded drift
perturbations. This is the ordinary (non-stopped) comparison between the two
clipped corrector laws using the same guide. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
local notation "E" => EuclideanSpace ℝ ι
variable {h η : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ξ)}
variable {P : Measure Ω} {Q : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

private theorem hellinger_congr_second {A : Type*} [MeasurableSpace A]
    {P Q R : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (h : Q = R) : squaredHellinger P Q = squaredHellinger P R := by subst R; rfl

set_option maxHeartbeats 1700000 in
theorem boundedPerturbation_path_hellinger
    (hη : 0 < η) (hX : IsWeakAdditiveSolution hh η x b F P B X)
    (hb : Measurable (fun p : Icc 0 h × E => b p.1 p.2))
    (hbLocal : IsLocallyBoundedDrift h b)
    (f : ℝ → E → E) (hf : Measurable (fun p : Icc 0 h × E => f p.1 p.2))
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ t : Icc 0 h, ∀ y, ‖f t y‖ ≤ R)
    (hY : IsWeakAdditiveSolution hh η x (fun t y => b t y+f t y) G Q C Y) :
    let _ : IsProbabilityMeasure P := hX.brownian.probability
    let _ : IsProbabilityMeasure Q := hY.brownian.probability
    squaredHellinger (P.map X) (Q.map Y) ≤
      (1/(4*η))*(∫ w, pathDriftEnergyReal f (fun _ _ => 0) w ∂P.map X) := by
  let : IsProbabilityMeasure P := hX.brownian.probability
  let : IsProbabilityMeasure Q := hY.brownian.probability
  let Θ := normalizedClippedField η f X
  let hΘ := normalizedClippedField_progressive hX f hf
  let K := R/Real.sqrt (2*η)
  let hK : 0 ≤ K := by dsimp [K]; positivity
  let hΘK := normalizedClippedField_bound (Z := X) hη f R hbound
  let T := filteredEndpointTiltedMeasure hX.brownian Θ hΘ hK hΘK 1
  let W := filteredCompensatedPath (hab := hh) (B := B) Θ hΘ hK hΘK 1
  let : IsProbabilityMeasure T :=
    isProbabilityMeasure_filteredEndpointTiltedMeasure hX.brownian Θ hΘ hK hΘK 1
  have ht : IsWeakAdditiveSolution hh η x (fun t y => b t y+f t y) F T W X :=
    weakSolution_of_clipped_tilt hη hX f hf R hR hbound
  have hlaw : T.map X = Q.map Y :=
    ht.uniqueness_in_law_relativeBorel hη (hb.add hf)
      (locallyBounded_add_bounded hbLocal f R hR hbound) hY
  have hcomp := (squaredHellinger_map_le P T X hX.measurable).trans
    (filteredTilt_reverse_hellinger hX.brownian Θ hΘ hK hΘK 1)
  have hscale : ∀ w, filteredFieldEnergy (a := 0) (b := h) (intervalZero Θ) w =
      (1/(2*η))*pathDriftEnergyReal f (fun _ _ => 0) (X w) := by
    intro w
    unfold filteredFieldEnergy pathDriftEnergyReal
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [intervalZero,ht,dite_true,Θ,normalizedClippedField,sub_zero,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,
      Real.sq_sqrt (show 0 ≤ 2*η by positivity)]
    ring
  have hM : Measurable (pathDriftEnergyReal (h := h) f (fun _ _ => 0)) := by
    have he := funext (pathDriftEnergyReal_intervalDriftExtension (h := h) f (fun _ _ => 0))
    rw [← he]
    exact measurable_pathDriftEnergyReal _ _ (measurable_intervalDriftExtension f hf)
      (measurable_intervalDriftExtension (fun _ _ => 0) measurable_const)
  simp_rw [hscale] at hcomp
  rw [integral_const_mul, ← integral_map hX.measurable.aemeasurable hM.aestronglyMeasurable,
    ← mul_assoc] at hcomp
  have hc : (1:ℝ)^2/2*(1/(2*η)) = 1/(4*η) := by ring
  rw [hc] at hcomp
  exact (hellinger_congr_second (P := P.map X) hlaw).symm.le.trans hcomp

end SqrtDiffusion.Corrector.November
