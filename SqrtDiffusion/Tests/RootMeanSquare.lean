import SqrtDiffusion.Posterior.GaussianLinearMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # Sharp Lp aggregation of root mean square errors

Minkowski is used at exponent p/2. The errors need not be independent.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SqrtDiffusion.Tests

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]

/-- Actual root mean square of a finite array of errors. -/
def rootMeanSquare (J : ℕ) (f : Fin J → Ω → F) (ω : Ω) : ℝ :=
  Real.sqrt ((J : ℝ)⁻¹ * ∑ i, ‖f i ω‖ ^ 2)

/-- Genuine Lp inputs make their root mean square a.e. strongly measurable. -/
theorem aestronglyMeasurable_rootMeanSquare (μ : Measure Ω) (J : ℕ) (p : ℝ)
    (f : Fin J → Ω → F) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) :
    AEStronglyMeasurable (rootMeanSquare J f) μ := by
  have hs : AEStronglyMeasurable (fun ω => ∑ i, ‖f i ω‖ ^ 2) μ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hf i).aestronglyMeasurable.norm.pow 2)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable (hs.const_smul (J : ℝ)⁻¹)

/-- Per-node budgets give the sharp RMS Lp bound, with no independence or union factor. -/
theorem rootMeanSquare_memLp_bound (μ : Measure Ω) (J : ℕ) (hJ : 0 < J) (p : ℝ) (hp : 2 ≤ p)
    (f : Fin J → Ω → F) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (B : Fin J → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B i)) :
    MemLp (rootMeanSquare J f) (ENNReal.ofReal p) μ ∧
      eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Real.sqrt ((J : ℝ)⁻¹ * ∑ i, B i ^ 2)) := by
  have hr := aestronglyMeasurable_rootMeanSquare μ J p f hf
  have hq : 1 ≤ ENNReal.ofReal (p / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p / 2 by linarith)
  have hexp : ENNReal.ofReal (p / 2) * ENNReal.ofReal 2 = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ p / 2)]
    congr 1
    ring
  have hnorm (i : Fin J) :
      eLpNorm (fun ω => ‖f i ω‖ ^ 2) (ENNReal.ofReal (p / 2)) μ =
        eLpNorm (f i) (ENNReal.ofReal p) μ ^ 2 := by
    simpa only [Real.rpow_two, ENNReal.rpow_two, hexp] using
      (eLpNorm_norm_rpow (p := ENNReal.ofReal (p / 2)) (f i) (hf i).aestronglyMeasurable
        (by norm_num : 0 < (2 : ℝ)))
  have hrnorm : eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ^ 2 =
      eLpNorm (fun ω => (J : ℝ)⁻¹ * ∑ i, ‖f i ω‖ ^ 2) (ENNReal.ofReal (p / 2)) μ := by
    have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (p / 2)) (rootMeanSquare J f) hr
      (by norm_num : 0 < (2 : ℝ))
    simp only [Real.rpow_two, ENNReal.rpow_two, hexp] at h
    rw [← h]
    apply eLpNorm_congr_ae
    filter_upwards [] with ω
    simp only [rootMeanSquare, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by positivity)
  have hs : eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ^ 2 ≤
      ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ i, B i ^ 2) := by
    rw [hrnorm]
    have hsmul : (fun ω => (J : ℝ)⁻¹ * ∑ i, ‖f i ω‖ ^ 2) =
        (J : ℝ)⁻¹ • (∑ i, fun ω => ‖f i ω‖ ^ 2) := by
      funext ω
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ (J : ℝ)⁻¹)]
    apply (mul_le_mul' le_rfl (eLpNorm_sum_le hq)).trans
    simp only [hnorm]
    have hsum : (∑ i, eLpNorm (f i) (ENNReal.ofReal p) μ ^ 2) ≤ ∑ i, ENNReal.ofReal (B i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left' (hbound i) 2)
    apply (mul_le_mul' le_rfl hsum).trans_eq
    simp only [← ENNReal.ofReal_pow (hB _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (B i)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (J : ℝ)⁻¹)]
  have hfinal : eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.sqrt ((J : ℝ)⁻¹ * ∑ i, B i ^ 2)) := by
    apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (by positivity)]
    exact hs
  exact ⟨lt_of_le_of_lt hfinal ENNReal.ofReal_lt_top, hfinal⟩

/-- The sharp bound in terms of the actual finite node Lp norms. -/
theorem rootMeanSquare_memLp_bound_actual (μ : Measure Ω) (J : ℕ) (hJ : 0 < J)
    (p : ℝ) (hp : 2 ≤ p) (f : Fin J → Ω → F) (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) :
    MemLp (rootMeanSquare J f) (ENNReal.ofReal p) μ ∧
      eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
        (Real.sqrt ((J : ℝ)⁻¹ * ∑ i, (eLpNorm (f i) (ENNReal.ofReal p) μ).toReal ^ 2)) := by
  apply rootMeanSquare_memLp_bound μ J hJ p hp f hf
    (fun i => (eLpNorm (f i) (ENNReal.ofReal p) μ).toReal) (fun _ => ENNReal.toReal_nonneg)
  intro i
  rw [ENNReal.ofReal_toReal (hf i).eLpNorm_ne_top]

/-- A uniform node bound gives the same RMS bound, including zero errors. -/
theorem rootMeanSquare_memLp_bound_uniform (μ : Measure Ω) (J : ℕ) (hJ : 0 < J)
    (p B : ℝ) (hp : 2 ≤ p) (hB : 0 ≤ B) (f : Fin J → Ω → F)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    MemLp (rootMeanSquare J f) (ENNReal.ofReal p) μ ∧
      eLpNorm (rootMeanSquare J f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
  have h := rootMeanSquare_memLp_bound μ J hJ p hp f hf (fun _ => B) (fun _ => hB) hbound
  have heq : Real.sqrt ((J : ℝ)⁻¹ * ∑ _ : Fin J, B ^ 2) = B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hJ.ne'), one_mul, Real.sqrt_sq hB]
  simpa only [heq] using h

/-- Real-order Markov from an actual Lp norm bound at a strictly positive threshold. -/
theorem measure_norm_gt_le_of_lp_bound (μ : Measure Ω) (p B threshold : ℝ) (hp : 0 < p)
    (hB : 0 ≤ B) (hthreshold : 0 < threshold) (f : Ω → F)
    (hbound : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    μ {ω | threshold < ‖f ω‖} ≤ ENNReal.ofReal ((B / threshold) ^ p) := by
  have hm := meas_ge_le_mul_pow_eLpNorm_enorm (μ := μ) (f := f)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr hthreshold).ne' (by simp)
  have hsubset : {ω | threshold < ‖f ω‖} ⊆ {ω | ENNReal.ofReal threshold ≤ ‖f ω‖ₑ} := by
    intro ω hω
    change ENNReal.ofReal threshold ≤ ‖f ω‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hω.le
  apply ((measure_mono hsubset).trans hm).trans
  rw [ENNReal.toReal_ofReal hp.le]
  apply (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hbound hp.le)).trans_eq
  rw [← ENNReal.ofReal_inv_of_pos hthreshold,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hthreshold.le) hp.le,
    ENNReal.ofReal_rpow_of_nonneg hB hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hthreshold.le) p)]
  congr 1
  rw [← Real.mul_rpow (inv_nonneg.mpr hthreshold.le) hB]
  congr 1
  ring

/-- Uniform node bounds give an RMS tail without a union factor. -/
theorem rootMeanSquare_tail_bound_uniform (μ : Measure Ω) (J : ℕ) (hJ : 0 < J)
    (p B threshold : ℝ) (hp : 2 ≤ p) (hB : 0 ≤ B) (hthreshold : 0 < threshold) (f : Fin J → Ω → F)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    μ {ω | threshold < rootMeanSquare J f ω} ≤ ENNReal.ofReal ((B / threshold) ^ p) := by
  have hh := rootMeanSquare_memLp_bound_uniform μ J hJ p B hp hB f hf hbound
  have hm := measure_norm_gt_le_of_lp_bound μ p B threshold (by linarith) hB hthreshold (rootMeanSquare J f) hh.2
  simpa only [rootMeanSquare, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hm

/-- Relative real-order tail with the explicit positive budget guard. -/
theorem rootMeanSquare_relative_tail_bound (μ : Measure Ω) (J : ℕ) (hJ : 0 < J)
    (p B κ : ℝ) (hp : 2 ≤ p) (hB : 0 < B) (hκ : 0 < κ) (f : Fin J → Ω → F)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    μ {ω | κ * B < rootMeanSquare J f ω} ≤ ENNReal.ofReal (κ ^ (-p)) := by
  apply (rootMeanSquare_tail_bound_uniform μ J hJ p B (κ * B) hp hB.le
    (mul_pos hκ hB) f hf hbound).trans_eq
  congr 1
  rw [show B / (κ * B) = κ⁻¹ by field_simp]
  exact (Real.rpow_neg_eq_inv_rpow κ p).symm

end SqrtDiffusion.Tests
