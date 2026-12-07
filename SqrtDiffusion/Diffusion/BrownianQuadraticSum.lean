import SqrtDiffusion.Diffusion.BrownianIncrementBounds

/-! # Genuine L2 bounds for finite sums of squared Brownian increments

Finite Minkowski needs no independence between the chosen cells.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H κ : Type*} [Fintype ι] [MeasurableSpace H] [Fintype κ] {a b : ℝ}

theorem eLpNorm_two_le_of_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Ω} {f : Ω → V} (hf : MemLp f 2 μ) {R : ℝ} (hR : 0≤R)
    (hb : (∫ ω,‖f ω‖^2 ∂μ)≤R^2) : eLpNorm f 2 μ≤ENNReal.ofReal R := by
  have he : (eLpNorm f 2 μ)^2=ENNReal.ofReal (∫ ω,‖f ω‖^2 ∂μ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
    rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
      (Filter.Eventually.of_forall (fun ω => by positivity))]
    convert h using 1 <;> norm_num [ENNReal.rpow_two,ENNReal.ofReal_pow,ofReal_norm]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).mp
  simp only [ENNReal.rpow_two]
  rw [he,← ENNReal.ofReal_pow hR]
  exact ENNReal.ofReal_le_ofReal hb

theorem memLp_brownianVectorIncrement_sq_two (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (s t : Icc a b) :
    MemLp (fun ω : H × VectorPath a b ι => ‖brownianVectorIncrement s t ω‖^2) 2
      (μ.prod (vectorPathLaw hab ι)) := by
  apply (memLp_two_iff_integrable_sq (((measurable_brownianVectorIncrement (ι := ι) (H := H) s t).norm.pow_const 2).aestronglyMeasurable)).mpr
  have hi := (memLp_brownianVectorIncrement_four (ι := ι) hab μ s t).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  convert hi using 1
  funext ω
  ring

theorem eLpNorm_brownianVectorIncrement_sq_two_le (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) :
    eLpNorm (fun ω : H × VectorPath a b ι => ‖brownianVectorIncrement s t ω‖^2) 2
      (μ.prod (vectorPathLaw hab ι))≤ENNReal.ofReal (Real.sqrt 3*(Fintype.card ι:ℝ)*(t.val-s.val)) := by
  have hwidth : 0≤t.val-s.val := sub_nonneg.mpr hst
  apply eLpNorm_two_le_of_integral (memLp_brownianVectorIncrement_sq_two hab μ s t) (by positivity)
  have hb := integral_brownianVectorIncrement_norm_four_le (ι := ι) hab μ hst
  have he : (fun ω : H × VectorPath a b ι => ‖‖brownianVectorIncrement s t ω‖^2‖^2)=
      (fun ω => ‖brownianVectorIncrement s t ω‖^4) := by
    funext ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    ring
  rw [he]
  apply hb.trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

def brownianQuadraticSum (r q : κ → Icc a b) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k,‖brownianVectorIncrement (r k) (q k) ω‖^2

theorem memLp_brownianQuadraticSum_two (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (r q : κ → Icc a b) :
    MemLp (brownianQuadraticSum (ι := ι) r q) 2 (μ.prod (vectorPathLaw hab ι)) := by
  exact memLp_finsetSum _ (fun k _ => memLp_brownianVectorIncrement_sq_two hab μ (r k) (q k))

theorem eLpNorm_brownianQuadraticSum_two_le (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (r q : κ → Icc a b) (horder : ∀ k,r k≤q k) :
    eLpNorm (brownianQuadraticSum (ι := ι) r q) 2 (μ.prod (vectorPathLaw hab ι))≤
      ENNReal.ofReal (Real.sqrt 3*(Fintype.card ι:ℝ)*∑ k,((q k).val-(r k).val)) := by
  classical
  have he : brownianQuadraticSum (ι := ι) (H := H) r q=
      ∑ k : κ,(fun ω : H × VectorPath a b ι => ‖brownianVectorIncrement (r k) (q k) ω‖^2) := by
    funext ω
    simp [brownianQuadraticSum]
  rw [he]
  calc
    _ ≤ ∑ k : κ,eLpNorm (fun ω : H × VectorPath a b ι => ‖brownianVectorIncrement (r k) (q k) ω‖^2) 2
        (μ.prod (vectorPathLaw hab ι)) := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : κ,ENNReal.ofReal (Real.sqrt 3*(Fintype.card ι:ℝ)*((q k).val-(r k).val)) :=
      Finset.sum_le_sum (fun k _ => eLpNorm_brownianVectorIncrement_sq_two_le hab μ (horder k))
    _ = _ := by
      have hwidth (k : κ) : 0≤(q k).val-(r k).val := sub_nonneg.mpr (horder k)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (hwidth k)),← Finset.mul_sum]

end SqrtDiffusion.Diffusion
