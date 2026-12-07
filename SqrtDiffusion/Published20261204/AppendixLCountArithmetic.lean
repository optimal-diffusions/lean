import SqrtDiffusion.Published20261204.AppendixLProgram
import SqrtDiffusion.Digestion.ScalarBridge

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Digestion
open scoped ENNReal
namespace SqrtDiffusion.Published20261204

/-- The log floor used for the documented finite auxiliary. -/
theorem appendixL_paperLog_zero_bounds {d η δ ε : ℝ} (hd : 1 ≤ d)
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ paperLog 0 d η δ ε ∧
      Real.log (2*d/(η*δ*ε)) ≤ paperLog 0 d η δ ε := by
  have hden : 0 < η*δ*ε := mul_pos (mul_pos hη hδ) hε
  have hden1 : η*δ*ε ≤ 1 := by
    calc
      η*δ*ε ≤ 1*1*1 :=
        mul_le_mul (mul_le_mul hη1 hδ1 hδ.le zero_le_one) hε1 hε.le (by norm_num)
      _ = 1 := by norm_num
  have harg : 2 ≤ 2*d/(η*δ*ε) := by
    apply (le_div_iff₀ hden).2
    linarith only [hd,hden1]
  have hloghalf := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1:ℝ)/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hloghalf
  have ht : (1/2:ℝ) ≤ Real.log 2 := by linarith
  have hlogarg := ht.trans (Real.log_le_log (by norm_num) harg)
  have hC : 4 ≤ logConstant 0 := by
    have hl : 0 ≤ Real.log (accuracyDivisor 0)/Real.log 2 :=
      div_nonneg (Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans (accuracyDivisor_ge_four 0)))
        (Real.log_pos (by norm_num)).le
    unfold logConstant
    simp only [mul_zero,add_zero,Real.sqrt_zero]
    linarith
  have hm := mul_le_mul_of_nonneg_right hC (show 0 ≤ Real.log (2*d/(η*δ*ε)) by linarith)
  unfold paperLog
  constructor <;> linarith only [hm,hlogarg]

/-- Convert the checked auxiliary's usual integrable expected count to
an extended-real integral for the exact primitive coin driver. -/
theorem appendixL_count_lintegral {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (count : W → ℕ) {Q : ℝ}
    (hi : Integrable (fun w => (count w:ℝ)) μ)
    (hQ : (∫ w, (count w:ℝ) ∂μ) ≤ Q) :
    (∫⁻ w, (count w:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal Q := by
  have hn : 0 ≤ᵐ[μ] (fun w => (count w:ℝ)) := .of_forall fun w => Nat.cast_nonneg _
  have hfin := (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral
  simp only [← ENNReal.ofReal_natCast (count _)]
  rw [← ENNReal.ofReal_toReal hfin.ne, ← integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal hQ

/-- Expected fallback charge at the posted weight. -/
theorem appendixL_expected_charge {s η L acc K : ℝ} (hs : 1 ≤ s)
    (hη : 0 ≤ η) (hL : 1 ≤ L) (ha : 0 < acc) (ha1 : acc ≤ 1) (hK : 0 ≤ K) :
    ENNReal.ofReal (1-appendixLTheta s acc) * ENNReal.ofReal ((Real.sqrt s+η*s)*L^6) +
      ENNReal.ofReal (appendixLTheta s acc)*ENNReal.ofReal (K*(s*L^2+L^3)) ≤
      ENNReal.ofReal ((1+2*K)*((Real.sqrt s+η*s)*L^6)) := by
  let θ := appendixLTheta s acc
  let B := (Real.sqrt s+η*s)*L^6
  let Q := s*L^2+L^3
  obtain ⟨hθ0,_,hθh⟩ := appendixLTheta_bounds hs ha ha1
  have hθ1 : θ ≤ 1 := hθh.trans (by norm_num)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hrare := mul_le_mul_of_nonneg_left (appendixL_weighted_auxiliary_cost hs hη hL ha ha1) hK
  change ENNReal.ofReal (1-θ)*ENNReal.ofReal B + ENNReal.ofReal θ*ENNReal.ofReal (K*Q) ≤ _
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
    ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ1) hB)
      (mul_nonneg hθ0.le (mul_nonneg hK hQ))]
  apply ENNReal.ofReal_le_ofReal
  have hprim : (1-θ)*B ≤ B := by
    calc
      (1-θ)*B ≤ 1*B := mul_le_mul_of_nonneg_right (by linarith only [hθ0]) hB
      _ = B := one_mul _
  have hrare' : θ*(K*Q) ≤ (2*K)*B := by
    calc
      θ*(K*Q) = K*(θ*Q) := by ring
      _ ≤ K*(2*(Real.sqrt s+η*s)*L^6) := hrare
      _ = (2*K)*B := by dsimp only [B]; ring
  change (1-θ)*B+θ*(K*Q) ≤ (1+2*K)*B
  nlinarith only [hprim,hrare']

/-- Upgrade the exact extended count to an ordinary integrable expectation
once the actual interpreted count is known to be measurable. -/
theorem appendixL_count_integrable_and_expect {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (count : W → ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hm : Measurable count)
    (he : (∫⁻ w, (count w:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal Q) :
    Integrable (fun w => (count w:ℝ)) μ ∧ (∫ w, (count w:ℝ) ∂μ) ≤ Q := by
  have hmr : Measurable (fun w => (count w:ℝ)) := by fun_prop
  have hn : 0 ≤ᵐ[μ] (fun w => (count w:ℝ)) := .of_forall fun w => Nat.cast_nonneg _
  have he' : (∫⁻ w, ENNReal.ofReal (count w:ℝ) ∂μ) ≤ ENNReal.ofReal Q := by
    simpa only [ENNReal.ofReal_natCast] using he
  refine ⟨⟨hmr.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (he'.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hmr.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he').trans_eq (ENNReal.toReal_ofReal hQ)

end SqrtDiffusion.Published20261204
