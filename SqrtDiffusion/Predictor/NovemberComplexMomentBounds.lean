import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Tail and directional estimates for normalized complex likelihoods.
The cutoff at Euler's number is the one used in the November predictor. -/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem normalized_exp_norm_rpow_le (B Z : ℂ) {p : ℝ}
    (hp : 0 ≤ p) (hZ : (3 / 4 : ℝ) ≤ ‖Z‖) :
    ‖Complex.exp B / Z‖ ^ p ≤
      (4 / 3 : ℝ) ^ p * Real.exp (p * (B.re + |B.im|)) := by
  have hz : 0 < ‖Z‖ := by linarith
  rw [norm_div, Complex.norm_exp]
  have hdiv : Real.exp B.re / ‖Z‖ ≤ (4 / 3 : ℝ) * Real.exp (B.re + |B.im|) := by
    calc
      _ ≤ Real.exp B.re / (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hZ
      _ = (4 / 3 : ℝ) * Real.exp B.re := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ ≤ ((4 / 3 : ℝ) * Real.exp (B.re + |B.im|)) ^ p :=
      Real.rpow_le_rpow (by positivity) hdiv hp
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (B.re + |B.im|)]

def expCutoffTail (ρ : Ω → ℂ) (x : Ω) : ℝ :=
  if Real.exp 1 < ‖ρ x‖ then ‖ρ x‖ else 0

omit [MeasurableSpace Ω] in
theorem expCutoffTail_sq_le (ρ : Ω → ℂ) {p : ℝ} (hp : 2 ≤ p) (x : Ω) :
    expCutoffTail ρ x ^ 2 ≤ Real.exp (2 - p) * ‖ρ x‖ ^ p := by
  unfold expCutoffTail
  split_ifs with h
  · have hr : 0 < ‖ρ x‖ := (Real.exp_pos 1).trans h
    have hx : ‖ρ x‖ ^ (2 - p) ≤ Real.exp (2 - p) := by
      calc
        _ ≤ (Real.exp 1) ^ (2-p) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h.le (by linarith)
        _ = _ := by rw [← Real.exp_mul, one_mul]
    calc
      ‖ρ x‖ ^ (2 : ℕ) = ‖ρ x‖ ^ (2 : ℝ) := by norm_num
      _ = ‖ρ x‖ ^ (2 - p) * ‖ρ x‖ ^ p := by
        rw [← Real.rpow_add hr]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hr.le _)
  · simp
    positivity

private theorem integral_mul_two (μ : Measure Ω) {f g : Ω → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hfp := (memLp_two_iff_integrable_sq hfm).2 hf
  have hgp := (memLp_two_iff_integrable_sq hgm).2 hg
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) h₂
    (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by convert hfp using 1; norm_num)
    (by convert hgp using 1; norm_num)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh

/-- The rare, large-likelihood part of the raw second moment is bounded by
the ordinary fourth moment, times the exponentially small likelihood multiplier. -/
theorem normalized_exp_tail_weighted (μ : Measure Ω) {B : Ω → ℂ} {Z : ℂ} {p ℓ : ℝ}
    {r : Ω → ℝ} (hp : 2 ≤ p) (hZ : (3 / 4 : ℝ) ≤ ‖Z‖)
    (hB : Measurable B) (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    (hr4 : Integrable (fun x => r x ^ 2) μ)
    (hpot : Integrable (fun x => Real.exp (p * ((B x).re + |(B x).im|))) μ)
    (hpotBd : (∫ x, Real.exp (p * ((B x).re + |(B x).im|)) ∂μ) ≤ Real.exp ℓ) :
    let ρ := fun x => Complex.exp (B x) / Z
    (∫ x, r x * expCutoffTail ρ x ∂μ) ≤ Real.sqrt (∫ x, r x ^ 2 ∂μ) *
      Real.sqrt (Real.exp (2 - p) * ((4 / 3 : ℝ) ^ p * Real.exp ℓ)) := by
  dsimp only
  let ρ := fun x => Complex.exp (B x) / Z
  let g := expCutoffTail ρ
  have hρm : Measurable ρ := by unfold ρ; fun_prop
  have hgm : Measurable g := by
    unfold g expCutoffTail
    exact hρm.norm.piecewise (measurableSet_lt measurable_const hρm.norm) measurable_const
  have hg₀ (x : Ω) : 0 ≤ g x := by unfold g expCutoffTail; split <;> positivity
  let k := Real.exp (2 - p) * (4 / 3 : ℝ) ^ p
  have hk : 0 ≤ k := by unfold k; positivity
  have hdom (x : Ω) : g x ^ 2 ≤ k * Real.exp (p * ((B x).re + |(B x).im|)) := by
    calc
      _ ≤ Real.exp (2-p) * ‖ρ x‖ ^ p := expCutoffTail_sq_le ρ hp x
      _ ≤ Real.exp (2-p) * ((4/3:ℝ)^p * Real.exp (p * ((B x).re + |(B x).im|))) :=
        mul_le_mul_of_nonneg_left (normalized_exp_norm_rpow_le (B x) Z (by linarith) hZ)
          (Real.exp_pos _).le
      _ = _ := by unfold k; ring
  have hi : Integrable (fun x => k * Real.exp (p * ((B x).re + |(B x).im|))) μ :=
    hpot.const_mul k
  have hg2 : Integrable (fun x => g x ^ 2) μ := hi.mono'
    (hgm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by simpa using hdom x)
  have hgi : (∫ x, g x ^ 2 ∂μ) ≤ k * Real.exp ℓ := by
    calc
      _ ≤ ∫ x, k * Real.exp (p * ((B x).re + |(B x).im|)) ∂μ := integral_mono hg2 hi hdom
      _ = k * ∫ x, Real.exp (p * ((B x).re + |(B x).im|)) ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpotBd hk
  change (∫ x, r x * g x ∂μ) ≤ _
  refine (integral_mul_two μ hr₀ hg₀ hr.aestronglyMeasurable hgm.aestronglyMeasurable hr4 hg2).trans ?_
  rw [← mul_assoc]
  gcongr


/-- Centering the signal lets each velocity component use its directional second
moment, rather than the dimension-dependent trace of the covariance. -/
theorem centered_directional_integral_norm_le (μ : Measure Ω) {f : Ω → ℝ} {ρ : Ω → ℂ}
    (hf : Measurable f) (hρ : Measurable ρ) (hf1 : Integrable f μ)
    (hf0 : (∫ x, f x ∂μ) = 0) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hρ2 : Integrable (fun x => ‖ρ x - 1‖ ^ 2) μ) :
    ‖∫ x, (f x : ℂ) * ρ x ∂μ‖ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, ‖ρ x - 1‖ ^ 2 ∂μ) := by
  have hfa := hf.norm.aestronglyMeasurable (μ := μ)
  have hρa : AEStronglyMeasurable (fun x => ‖ρ x - 1‖) μ :=
    (hρ.sub measurable_const).norm.aestronglyMeasurable
  have hfa2 : Integrable (fun x => ‖f x‖ ^ 2) μ := by simpa [Real.norm_eq_abs] using hf2
  have hfi : MemLp (fun x => ‖f x‖) 2 μ := (memLp_two_iff_integrable_sq hfa).2 hfa2
  have hρi : MemLp (fun x => ‖ρ x - 1‖) 2 μ := (memLp_two_iff_integrable_sq hρa).2 hρ2
  have hmul : Integrable (fun x => ‖f x‖ * ‖ρ x - 1‖) μ :=
    hfi.integrable_mul hρi
  have hfc : Integrable (fun x => (f x : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hf1
  have hprod : Integrable (fun x => (f x : ℂ) * (ρ x - 1)) μ :=
    hmul.mono' ((Complex.continuous_ofReal.measurable.comp hf).mul
      (hρ.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  have hEq : (∫ x, (f x : ℂ) * ρ x ∂μ) = ∫ x, (f x : ℂ) * (ρ x - 1) ∂μ := by
    calc
      _ = ∫ x, (f x : ℂ) * (ρ x - 1) + (f x : ℂ) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      _ = _ := by rw [integral_add hprod hfc, integral_complex_ofReal, hf0, Complex.ofReal_zero, add_zero]
  rw [hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_real]
  simpa [Real.norm_eq_abs] using integral_mul_two μ
    (fun x => norm_nonneg (f x)) (fun x => norm_nonneg (ρ x - 1)) hfa hρa hfa2 hρ2


/-- A large-p potential bound yields genuine square integrability of the density. -/
theorem normalized_exp_integrable_sq (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Ω → ℂ} {Z : ℂ} {p : ℝ} (hp : 2 ≤ p) (hZ : (3 / 4 : ℝ) ≤ ‖Z‖)
    (hB : Measurable B)
    (hpot : Integrable (fun x => Real.exp (p * ((B x).re + |(B x).im|))) μ) :
    Integrable (fun x => ‖Complex.exp (B x) / Z‖ ^ 2) μ := by
  let ρ := fun x => Complex.exp (B x) / Z
  let W := fun x => Real.exp (p * ((B x).re + |(B x).im|))
  let k := Real.exp (2 - p) * (4 / 3 : ℝ) ^ p
  have hi : Integrable (fun x => (Real.exp 1)^2 + k * W x) μ :=
    (integrable_const _).add (hpot.const_mul k)
  refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hlarge : Real.exp 1 < ‖ρ x‖
  · have h := expCutoffTail_sq_le ρ hp x
    rw [expCutoffTail, ite_eq_left hlarge] at h
    calc
      _ ≤ Real.exp (2-p) * ‖ρ x‖ ^ p := h
      _ ≤ Real.exp (2-p) * ((4 / 3 : ℝ) ^ p * W x) :=
        mul_le_mul_of_nonneg_left (normalized_exp_norm_rpow_le (B x) Z (by linarith) hZ)
          (Real.exp_pos _).le
      _ ≤ _ := by unfold k; have := sq_nonneg (Real.exp 1); nlinarith only [this]
  · have h := pow_le_pow_left₀ (norm_nonneg (ρ x)) (le_of_not_gt hlarge) 2
    exact h.trans (le_add_of_nonneg_right (by unfold k W; positivity))

end SqrtDiffusion.Predictor.NovemberCausal
