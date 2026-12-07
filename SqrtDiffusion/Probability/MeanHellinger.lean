import SqrtDiffusion.Probability.Hellinger
import Mathlib.Probability.Moments.Variance

/-! Scalar mean comparison for the unhalved squared Hellinger convention. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem inner_toLp_eq_integral_mul (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

theorem integral_mul_sq_le_integral_sq_mul_integral_sq (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_toLp_eq_integral_mul μ f g hf hg,
    inner_toLp_eq_integral_mul μ f f hf hf,
    inner_toLp_eq_integral_mul μ g g hg hg] at h
  simpa only [pow_two] using h

theorem memLp_mul_sqrtDensity (μ ν : Measure Ω) [IsFiniteMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (hfν : AEStronglyMeasurable f ν) :
    MemLp (fun x ↦ f x * sqrtDensity μ ν x) 2 ν := by
  apply (memLp_two_iff_integrable_sq
    (hfν.mul (measurable_sqrtDensity μ ν).aestronglyMeasurable)).2
  have h := (integrable_toReal_rnDeriv_mul_iff hμν).2 hf.integrable_sq
  simpa only [Pi.mul_apply, mul_pow, sqrtDensity_sq, mul_comm] using h

theorem integral_sub_const_sq_eq_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → ℝ) (hg : MemLp g 2 P) (c : ℝ) :
    (∫ x, (g x - c) ^ 2 ∂P) = variance g P + ((∫ x, g x ∂P) - c) ^ 2 := by
  have hmem : MemLp (fun x ↦ g x - c) 2 P := hg.sub (memLp_const c)
  have hv := variance_eq_sub hmem
  rw [variance_sub_const hg.aestronglyMeasurable c] at hv
  have hm : (∫ x, g x - c ∂P) = (∫ x, g x ∂P) - c := by
    rw [integral_sub (hg.integrable one_le_two) (integrable_const c)]
    simp
  change variance g P = (∫ x, (g x - c) ^ 2 ∂P) - (∫ x, g x - c ∂P) ^ 2 at hv
  rw [hm] at hv
  linarith

theorem integral_sub_sq_le_two_hellinger_mul_integral_sq_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q) :
    ((∫ x, f x ∂P) - (∫ x, f x ∂Q)) ^ 2 ≤
      2 * squaredHellinger P Q * ((∫ x, f x ^ 2 ∂P) + (∫ x, f x ^ 2 ∂Q)) := by
  let ρ := P + Q
  let p := sqrtDensity P ρ
  let q := sqrtDensity Q ρ
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hfρ : MemLp f 2 ρ :=
    (memLp_two_iff_integrable_sq
      (hfP.aestronglyMeasurable.add_measure hfQ.aestronglyMeasurable)).2
      (hfP.integrable_sq.add_measure hfQ.integrable_sq)
  have hwp := memLp_mul_sqrtDensity P ρ hP f hfP hfρ.aestronglyMeasurable
  have hwq := memLp_mul_sqrtDensity Q ρ hQ f hfQ hfρ.aestronglyMeasurable
  have hu : MemLp (fun x ↦ p x - q x) 2 ρ :=
    (memLp_sqrtDensity P ρ).sub (memLp_sqrtDensity Q ρ)
  have hv : MemLp (fun x ↦ f x * (p x + q x)) 2 ρ := by
    convert hwp.add hwq using 1
    ext x
    dsimp [p, q]
    ring
  have hiP : Integrable (fun x ↦ (P.rnDeriv ρ x).toReal * f x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hP).2 (hfP.integrable one_le_two)
  have hiQ : Integrable (fun x ↦ (Q.rnDeriv ρ x).toReal * f x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hQ).2 (hfQ.integrable one_le_two)
  have hiP2 : Integrable (fun x ↦ (P.rnDeriv ρ x).toReal * f x ^ 2) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hP).2 hfP.integrable_sq
  have hiQ2 : Integrable (fun x ↦ (Q.rnDeriv ρ x).toReal * f x ^ 2) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hQ).2 hfQ.integrable_sq
  have hmean : (∫ x, (p x - q x) * (f x * (p x + q x)) ∂ρ) =
      (∫ x, f x ∂P) - (∫ x, f x ∂Q) := by
    calc
      (∫ x, (p x - q x) * (f x * (p x + q x)) ∂ρ) =
          ∫ x, (P.rnDeriv ρ x).toReal * f x - (Q.rnDeriv ρ x).toReal * f x ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          have h := sqrtDensity_sub_mul_add P Q ρ x
          change (p x - q x) * (p x + q x) = _ at h
          calc
            (p x - q x) * (f x * (p x + q x)) =
                ((p x - q x) * (p x + q x)) * f x := by ring
            _ = _ := by rw [h]; ring
      _ = (∫ x, f x ∂P) - (∫ x, f x ∂Q) := by
        rw [integral_sub hiP hiQ, integral_toReal_rnDeriv_mul hP,
          integral_toReal_rnDeriv_mul hQ]
  have hsecond : (∫ x, (f x * (p x + q x)) ^ 2 ∂ρ) ≤
      2 * ((∫ x, f x ^ 2 ∂P) + (∫ x, f x ^ 2 ∂Q)) := by
    calc
      (∫ x, (f x * (p x + q x)) ^ 2 ∂ρ) ≤
          ∫ x, 2 * ((P.rnDeriv ρ x).toReal * f x ^ 2 +
            (Q.rnDeriv ρ x).toReal * f x ^ 2) ∂ρ := by
        apply integral_mono hv.integrable_sq ((hiP2.add hiQ2).const_mul 2)
        intro x
        have h := mul_le_mul_of_nonneg_left (sq_add_sqrtDensity_le P Q ρ x) (sq_nonneg (f x))
        dsimp [p, q]
        nlinarith only [h]
      _ = 2 * ((∫ x, f x ^ 2 ∂P) + (∫ x, f x ^ 2 ∂Q)) := by
        rw [integral_const_mul, integral_add hiP2 hiQ2,
          integral_toReal_rnDeriv_mul hP, integral_toReal_rnDeriv_mul hQ]
  have hcs := integral_mul_sq_le_integral_sq_mul_integral_sq ρ
    (fun x ↦ p x - q x) (fun x ↦ f x * (p x + q x)) hu hv
  rw [hmean] at hcs
  change ((∫ x, f x ∂P) - (∫ x, f x ∂Q)) ^ 2 ≤
    squaredHellinger P Q * (∫ x, (f x * (p x + q x)) ^ 2 ∂ρ) at hcs
  have hmul := mul_le_mul_of_nonneg_left hsecond (squaredHellinger_nonneg P Q)
  nlinarith only [hcs, hmul]

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scalar mean–Hellinger inequality, with both second-moment domains explicit. -/
theorem mean_sub_sq_le_four_hellinger_mul_variance_add
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g : Ω → ℝ) (hgP : MemLp g 2 P) (hgQ : MemLp g 2 Q)
    (hH : squaredHellinger P Q ≤ (1 / 2 : ℝ)) :
    |(∫ x, g x ∂P) - (∫ x, g x ∂Q)| ^ 2 ≤
      4 * squaredHellinger P Q * (variance g P + variance g Q) := by
  let c := ((∫ x, g x ∂P) + (∫ x, g x ∂Q)) / 2
  have hfP : MemLp (fun x ↦ g x - c) 2 P := hgP.sub (memLp_const c)
  have hfQ : MemLp (fun x ↦ g x - c) 2 Q := hgQ.sub (memLp_const c)
  have h := integral_sub_sq_le_two_hellinger_mul_integral_sq_add P Q
    (fun x ↦ g x - c) hfP hfQ
  have hmP : (∫ x, g x - c ∂P) = (∫ x, g x ∂P) - c := by
    rw [integral_sub (hgP.integrable one_le_two) (integrable_const c)]
    simp
  have hmQ : (∫ x, g x - c ∂Q) = (∫ x, g x ∂Q) - c := by
    rw [integral_sub (hgQ.integrable one_le_two) (integrable_const c)]
    simp
  rw [hmP, hmQ, integral_sub_const_sq_eq_variance P g hgP c,
    integral_sub_const_sq_eq_variance Q g hgQ c] at h
  have habs : |(∫ x, g x ∂P) - (∫ x, g x ∂Q)| ^ 2 =
      ((∫ x, g x ∂P) - (∫ x, g x ∂Q)) ^ 2 := sq_abs _
  rw [habs]
  have hsmall := mul_le_mul_of_nonneg_right hH
    (sq_nonneg ((∫ x, g x ∂P) - (∫ x, g x ∂Q)))
  dsimp [c] at h
  nlinarith only [h, hsmall]

end SqrtDiffusion
