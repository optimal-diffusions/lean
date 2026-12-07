import SqrtDiffusion.Algorithm.V3KLAuxClipTailSufficiency
import SqrtDiffusion.Channel.PosteriorCentering
import SqrtDiffusion.Channel.Averaging
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Clipping tail of the auxiliary sampler

In the localization coupling from time `s` to time `s + Δ`, the posterior mean change
`W = 2 (m_{s+Δ}(Z) - e^Δ m_s(x))` is `2 e^Δ` times the conditional mean, given both
observations, of the centered posterior fluctuation at time `s`
(sufficiency, `localizationTriple_eq_compProd`). Conditional Jensen and the intrinsic
exponential moment bound give `E exp(|W|² / 1024) ≤ exp(16 d⋆)`, hence the tail bound
`E (|W| - R)_+² ≤ 1024 exp(16 d⋆ - R² / 1024)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL.Aux

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Posterior mean change in the localization coupling. -/
def meanChange (prior : Measure E) [IsProbabilityMeasure prior] (s Δ : ℝ) (p : E × E) : E :=
  (2 : ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
    Real.exp Δ • Channel.posteriorMean prior s p.1)

lemma measurable_meanChange (prior : Measure E) [IsProbabilityMeasure prior] (s Δ : ℝ) :
    Measurable (meanChange prior s Δ) := by
  have h1 : Measurable (fun p : E × E => Channel.posteriorMean prior (s + Δ) p.2) :=
    (Channel.measurable_posteriorMean prior).comp (f := fun p : E × E => (s + Δ, p.2))
      (by fun_prop)
  have h2 : Measurable (fun p : E × E => Channel.posteriorMean prior s p.1) :=
    (Channel.measurable_posteriorMean prior).comp (f := fun p : E × E => (s, p.1))
      (by fun_prop)
  unfold meanChange
  exact (h1.sub (h2.const_smul (Real.exp Δ))).const_smul (2 : ℝ)

/-- Jensen for `y ↦ exp (c |y|²)` against a probability measure, in lintegral form. -/
lemma ofReal_exp_norm_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → E) (hfm : Measurable f) (hf : MemLp f 2 μ)
    {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (Real.exp (c * ‖∫ ω, f ω ∂μ‖ ^ 2)) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ‖f ω‖ ^ 2)) ∂μ := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hsq : Integrable (fun ω => ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow'
  have h1 : ‖∫ ω, f ω ∂μ‖ ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm f
  have h2 : (∫ ω, ‖f ω‖ ∂μ) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω => norm_nonneg (f ω)) hfi.norm hsq
  have h3 : c * ‖∫ ω, f ω ∂μ‖ ^ 2 ≤ ∫ ω, c * ‖f ω‖ ^ 2 ∂μ := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2) hc
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h3)).trans ?_
  exact Channel.ofReal_exp_integral_le_lintegral_exp μ _ ((hfm.norm.pow_const 2).const_mul c)
    (hsq.const_mul c)

/-- The mean change is the posterior average, at the later time, of the scaled centered
fluctuation at time `s`. -/
lemma meanChange_eq_integral (prior : Measure E) [IsProbabilityMeasure prior] (s Δ : ℝ)
    (x Z : E) :
    meanChange prior s Δ (x, Z) = ∫ X, (2 * Real.exp Δ) • Channel.posteriorFluctuation prior s x X
      ∂Channel.posterior prior (s + Δ) Z := by
  have hX : Integrable (fun X : E => X) (Channel.posterior prior (s + Δ) Z) := by
    have h := Channel.memLp_posterior_nat prior (s + Δ) Z 1
    rw [Nat.cast_one] at h
    exact h.integrable le_rfl
  rw [integral_smul]
  unfold Channel.posteriorFluctuation
  have hY : Integrable (fun X : E => Real.exp s • X) (Channel.posterior prior (s + Δ) Z) :=
    hX.smul (Real.exp s)
  rw [integral_sub hY (integrable_const _), integral_smul, integral_const]
  simp only [probReal_univ, one_smul]
  unfold meanChange
  rw [Channel.posteriorMean_eq_smul_integral prior (s + Δ), Real.exp_add]
  simp only
  module

/-- Exponential moment of the mean change, by sufficiency, conditional Jensen, and the
intrinsic exponential moment bound at time `s`. -/
theorem lintegral_exp_meanChange_le (prior : Measure E) [IsProbabilityMeasure prior]
    {s Δ δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hsΔ : s + Δ ≤ -Real.log δ / 2) :
    ∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) * ‖meanChange prior s Δ p‖ ^ 2))
      ∂Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1) ≤
      ENNReal.ofReal (Real.exp (16 * Channel.intrinsicDimension (Fintype.card ι) δ
        prior.support)) := by
  set a := Real.exp (2 * Δ) - 1 with hadef
  have ha : 0 < a := by
    rw [hadef, sub_pos]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  have hscale : Oracle.queryScale a = Real.exp Δ := by
    rw [Oracle.queryScale, hadef, add_sub_cancel, show 2 * Δ = Δ + Δ by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos Δ).le]
  have htime : s + Real.log (Oracle.queryScale a) = s + Δ := by
    rw [hscale, Real.log_exp]
  -- the time-`s` integrand
  let H : E × E → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) *
    ‖(2 * Real.exp Δ) • Channel.posteriorFluctuation prior s q.1 q.2‖ ^ 2))
  have hfl : Measurable (fun q : E × E => Channel.posteriorFluctuation prior s q.1 q.2) :=
    (Channel.measurable_posteriorFluctuation prior).comp
      (f := fun q : E × E => ((s, q.1), q.2)) (by fun_prop)
  have hH : Measurable H := by
    have : Measurable (fun q : E × E =>
        (2 * Real.exp Δ) • Channel.posteriorFluctuation prior s q.1 q.2) :=
      hfl.const_smul (2 * Real.exp Δ)
    exact ((this.norm.pow_const 2).const_mul _).exp.ennreal_ofReal
  -- step 1: conditional Jensen
  have hstep1 : ∀ p : E × E,
      ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) * ‖meanChange prior s Δ p‖ ^ 2)) ≤
        ∫⁻ X, H (p.1, X) ∂laterPosteriorKernel prior (s + Δ) p := by
    rintro ⟨x, Z⟩
    rw [meanChange_eq_integral]
    simp only [laterPosteriorKernel, Kernel.comap_apply, H]
    refine ofReal_exp_norm_sq_integral_le _ _ ?_ ?_ (by norm_num)
    · unfold Channel.posteriorFluctuation
      fun_prop
    · have h0 : MemLp (fun X : E => X) 2 (Channel.posterior prior (s + Δ) Z) := by
        exact_mod_cast Channel.memLp_posterior_nat prior (s + Δ) Z 2
      have h : MemLp (fun X => Real.exp s • X - Channel.posteriorMean prior s x) 2
          (Channel.posterior prior (s + Δ) Z) :=
        (h0.const_smul (Real.exp s)).sub (memLp_const _)
      exact h.const_smul (2 * Real.exp Δ)
  -- step 2: sufficiency and the data marginal
  have hstep2 : ∫⁻ p, ∫⁻ X, H (p.1, X) ∂laterPosteriorKernel prior (s + Δ) p
        ∂Oracle.localizationCoupling prior s a = ∫⁻ q, H q ∂Channel.jointLaw prior s := by
    have hsuff := localizationTriple_eq_compProd prior s a ha
    rw [htime] at hsuff
    have hHq : Measurable (fun q : (E × E) × E => H (q.1.1, q.2)) := hH.comp (by fun_prop)
    rw [← Measure.lintegral_compProd hHq, ← hsuff, ← localizationTriple_data prior s a,
      lintegral_map hH (by fun_prop)]
  -- step 3: the intrinsic exponential moment bound
  have hpt : ∀ q : E × E, H q ≤
      ENNReal.ofReal (Real.exp ((1 / 32 : ℝ) * Channel.posteriorTheta prior s q.1 q.2)) := by
    intro q
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have he : Real.exp Δ ^ 2 ≤ 8 := by
      have h1 : Real.exp Δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hΔ1
      have h2 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos Δ]
    have hθ : ‖Channel.posteriorFluctuation prior s q.1 q.2‖ ^ 2 ≤
        Channel.posteriorTheta prior s q.1 q.2 := by
      unfold Channel.posteriorTheta
      linarith [abs_nonneg (inner ℝ (q.1 - Channel.posteriorMean prior s q.1)
        (Channel.posteriorFluctuation prior s q.1 q.2))]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior s q.1 q.2‖]
  have hint := Channel.joint_theta_exp_integrable_and_bound prior s
  have hbound := Channel.joint_theta_exp_le_intrinsic prior hδ
    (show s ≤ -Real.log δ / 2 by linarith)
  calc
    _ ≤ ∫⁻ p, ∫⁻ X, H (p.1, X) ∂laterPosteriorKernel prior (s + Δ) p
        ∂Oracle.localizationCoupling prior s a := lintegral_mono hstep1
    _ = ∫⁻ q, H q ∂Channel.jointLaw prior s := hstep2
    _ ≤ ∫⁻ q, ENNReal.ofReal (Real.exp ((1 / 32 : ℝ) * Channel.posteriorTheta prior s q.1 q.2))
        ∂Channel.jointLaw prior s := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ q, Real.exp ((1 / 32 : ℝ) * Channel.posteriorTheta prior s q.1 q.2)
        ∂Channel.jointLaw prior s) :=
      (ofReal_integral_eq_lintegral_ofReal hint.1
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

/-- Elementary tail estimate: `(t - R)_+² ≤ 1024 exp(-R²/1024) exp(t²/1024)`. -/
lemma sq_pos_part_le_exp {t R : ℝ} (hR : 0 ≤ R) :
    (max (t - R) 0) ^ 2 ≤
      1024 * Real.exp (-(1 / 1024 : ℝ) * R ^ 2) * Real.exp ((1 / 1024 : ℝ) * t ^ 2) := by
  have hpos : 0 < 1024 * Real.exp (-(1 / 1024 : ℝ) * R ^ 2) *
      Real.exp ((1 / 1024 : ℝ) * t ^ 2) := by positivity
  rcases le_total t R with htR | htR
  · rw [max_eq_right (by linarith)]
    simpa using hpos.le
  · rw [max_eq_left (by linarith), mul_assoc, ← Real.exp_add]
    set y := t - R
    have hy : (1 / 1024 : ℝ) * y ^ 2 ≤ -(1 / 1024 : ℝ) * R ^ 2 + (1 / 1024 : ℝ) * t ^ 2 := by
      have : t = y + R := by simp [y]
      rw [this]
      nlinarith [mul_nonneg (show 0 ≤ y by simp [y]; linarith) hR]
    have hexp := Real.add_one_le_exp ((1 / 1024 : ℝ) * y ^ 2)
    have hmono := Real.exp_le_exp.mpr hy
    nlinarith

/-- **Clipping tail in the localization coupling.** With `K1 = 1024`, `K2 = 16`,
`K3 = 1/1024`. -/
theorem localization_clipTail_le (prior : Measure E) [IsProbabilityMeasure prior]
    {s Δ R δ dstar : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hsΔ : s + Δ ≤ -Real.log δ / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hR : 0 ≤ R) :
    ∫⁻ p, ENNReal.ofReal ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
        Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2)
      ∂(Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) ≤
      ENNReal.ofReal (1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * R ^ 2)) := by
  set C := 1024 * Real.exp (-(1 / 1024 : ℝ) * R ^ 2)
  have hC : 0 ≤ C := by positivity
  have hmeas : Measurable (fun p : E × E =>
      ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) * ‖meanChange prior s Δ p‖ ^ 2))) :=
    (((measurable_meanChange prior s Δ).norm.pow_const 2).const_mul _).exp.ennreal_ofReal
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) * ‖meanChange prior s Δ p‖ ^ 2))
        ∂(Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (sq_pos_part_le_exp hR)
    _ = ENNReal.ofReal C * ∫⁻ p,
          ENNReal.ofReal (Real.exp ((1 / 1024 : ℝ) * ‖meanChange prior s Δ p‖ ^ 2))
        ∂(Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) :=
      lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (16 * dstar)) := by
      gcongr
      refine (lintegral_exp_meanChange_le prior hδ hΔ hΔ1 hsΔ).trans ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC]
      congr 1
      simp only [C]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- Real-integral version, with integrability of the integrand. -/
theorem localization_clipTail_integrable_and_le (prior : Measure E) [IsProbabilityMeasure prior]
    {s Δ R δ dstar : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hsΔ : s + Δ ≤ -Real.log δ / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hR : 0 ≤ R) :
    Integrable (fun p : E × E => (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
        Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2)
      (Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) ∧
    ∫ p, (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
        Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2
      ∂(Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) ≤
      1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * R ^ 2) := by
  have hl := localization_clipTail_le prior hδ hΔ hΔ1 hsΔ hdim hR
  have hm : Measurable (fun p : E × E => (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
      Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) :=
    (((measurable_meanChange prior s Δ).norm.sub_const R).max measurable_const).pow_const 2
  have hnn : 0 ≤ᵐ[Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)]
      (fun p : E × E => (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
        Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun p : E × E => (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + Δ) p.2 -
        Real.exp Δ • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2)
      (Oracle.localizationCoupling prior s (Real.exp (2 * Δ) - 1)) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact hl

end SqrtDiffusion.Algorithm.V3KL.Aux
