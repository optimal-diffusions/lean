import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import DiffusionLower.Revision20261203.PreprocessingSineSignedAverage
import SqrtDiffusion.Probability.TotalVariationDensity

/-! Signed conditional tests against the true fresh-seed output. The
conditional TV cost is the loss within the full saved history. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion SqrtDiffusion.Probability
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000

variable {H X Λ : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Λ]

theorem signed_test_abs_integral_gap_le_two_tv
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hF : Measurable f) (hB : ∀ x, |f x|≤1) :
    |(∫ x, f x ∂P)-(∫ x, f x ∂Q)| ≤ 2*totalVariationDistance P Q := by
  let ρ := P+Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  let p := fun x => (P.rnDeriv ρ x).toReal
  let q := fun x => (Q.rnDeriv ρ x).toReal
  have hp : Integrable p ρ := integrable_toReal_rnDeriv ρ P
  have hq : Integrable q ρ := integrable_toReal_rnDeriv ρ Q
  have hb : ∀ᵐ x ∂ρ, ‖f x‖≤1 :=
    Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB x)
  have hp' : Integrable (fun x => p x*f x) ρ :=
    (hp.norm.mul_const (1:ℝ)).mono' (hp.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (hb.mono fun x hx => by
        rw [Real.norm_eq_abs,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hq' : Integrable (fun x => q x*f x) ρ :=
    (hq.norm.mul_const (1:ℝ)).mono' (hq.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (hb.mono fun x hx => by
        rw [Real.norm_eq_abs,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hchange (M : Measure X) [IsProbabilityMeasure M] (hM : M ≪ ρ) :
      (∫ x, f x ∂M) = ∫ x, (M.rnDeriv ρ x).toReal*f x ∂ρ := by
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq M ρ hM]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
    rfl
  rw [hchange P hP,hchange Q hQ]
  change |(∫ x, p x*f x ∂ρ)-(∫ x, q x*f x ∂ρ)|≤_
  rw [← integral_sub hp' hq',totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
  have hi : Integrable (fun x => |p x*f x-q x*f x|) ρ := (hp'.sub hq').abs
  have hj : Integrable (fun x => |p x-q x|) ρ := (hp.sub hq).abs
  refine (abs_integral_le_integral_abs (f:=fun x => p x*f x-q x*f x)).trans ?_
  convert integral_mono hi hj (fun x => ?_) using 1
  · ring
  · rw [← sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)).trans_eq (mul_one _)

theorem signed_output_actual_conditional_integral
    (ν : Measure H) (fresh : Measure Λ) [IsProbabilityMeasure ν] [IsProbabilityMeasure fresh]
    (out : H × Λ → X) (hOut : Measurable out) (test : H × X → ℝ)
    (hTest : Measurable test) (hB : ∀ w, |test w|≤1) :
    let Q := fun h => fresh.map (fun l => out (h,l))
    (∫ h, ∫ x, test (h,x) ∂(Q h) ∂ν) =
      ∫ w, test (w.1,out w) ∂(ν.prod fresh) := by
  intro Q
  let g : H × Λ → ℝ := fun w => test (w.1,out w)
  have hg : Measurable g := hTest.comp (measurable_fst.prodMk hOut)
  have hi : Integrable g (ν.prod fresh) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun w => by simpa only [Real.norm_eq_abs] using hB (w.1,out w)))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with h
  exact integral_map ((hOut.comp measurable_prodMk_left).aemeasurable)
    ((hTest.comp measurable_prodMk_left).aestronglyMeasurable)

end
end DiffusionLower.Revision20261203
