import SqrtDiffusion.Algorithm.V3CorrectorTwoTilt
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedTilt
import SqrtDiffusion.Algorithm.Execution.CorrectorExactDrift

/-!
# Claim A, the score error step: exact clipped versus approximate clipped corrector

`prop:corrector` ("The score error"): for a fixed candidate and cache, the exact and approximate clipped
drifts differ by at most `(1+η) min{|m̂ - m|, 2R_h}` and `lem:drift-comparison` gives
`KL(P*_clip ‖ P_clip) ≤ (C/η) E_{P*_clip} ∫ min{|m̂ - m|², R_h²}`.

In the canonical labelled Brownian formulation of the corrector both laws are the terminal tilts
`auxiliaryTilt` (for the exact score `exactVarianceScore prior` and for an arbitrary measurable
approximate score) of the *same* reference law, with bounded progressive coefficients, so
`lem:drift-comparison` is a theorem here (`V3CorrectorTwoTilt`): in the clock coordinates `σ`,

`KL(Q* ‖ Q) = (1/4η) E_{Q*} ∫_0^{clock(h)} |D* - D|² dσ`,

where `D`, `D*` are the literal clipped normalized drifts `labelledDrift` evaluated along the baseline
coordinate.  The pointwise bound `|D* - D| ≤ e^{-ητ} min{(1+η)|y - y*|, 2R}` (`τ` the physical time of `σ`)
is proved for the radial clipping, which is the metric projection onto the ball and hence 1-Lipschitz.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Variational inequality of the radial projection onto the closed ball. -/
theorem inner_sub_correctorClip_le {R : ℝ} (hR : 0 ≤ R) (x y : E) (hy : ‖y‖ ≤ R) :
    inner ℝ (x - correctorClip R x) (y - correctorClip R x) ≤ 0 := by
  by_cases hx : ‖x‖ ≤ R
  · simp [correctorClip_of_norm_le hx]
  · rw [not_le] at hx
    have hxn : 0 < ‖x‖ := lt_of_le_of_lt hR hx
    rw [correctorClip_of_norm_gt hx]
    have e : x - (R / ‖x‖) • x = ((‖x‖ - R) / ‖x‖) • x := by
      match_scalars
      field_simp
    rw [e, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hxy : inner ℝ x y ≤ ‖x‖ * R :=
      (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hxn.le)
    have hc : 0 ≤ (‖x‖ - R) / ‖x‖ := div_nonneg (by linarith) hxn.le
    apply mul_nonpos_of_nonneg_of_nonpos hc
    have : R / ‖x‖ * ‖x‖ ^ 2 = R * ‖x‖ := by field_simp
    nlinarith

/-- The radial clipping is non-expansive (it is the metric projection onto the closed ball). -/
theorem norm_correctorClip_sub_le {R : ℝ} (hR : 0 ≤ R) (a b : E) :
    ‖correctorClip R a - correctorClip R b‖ ≤ ‖a - b‖ := by
  have hPa : ‖correctorClip R a‖ ≤ R := norm_correctorClip_le hR a
  have hPb : ‖correctorClip R b‖ ≤ R := norm_correctorClip_le hR b
  have h1 := inner_sub_correctorClip_le hR a _ hPb
  have h2 := inner_sub_correctorClip_le hR b _ hPa
  set Pa := correctorClip R a
  set Pb := correctorClip R b
  have hsq : ‖Pa - Pb‖ ^ 2 ≤ inner ℝ (a - b) (Pa - Pb) := by
    have e : inner ℝ (a - b) (Pa - Pb) = inner ℝ (a - Pa) (Pb - Pa) * (-1) +
        inner ℝ (b - Pb) (Pa - Pb) * (-1) + ‖Pa - Pb‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    rw [e]; nlinarith
  by_cases h0 : ‖Pa - Pb‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖Pa - Pb‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have : ‖Pa - Pb‖ ^ 2 ≤ ‖a - b‖ * ‖Pa - Pb‖ :=
      hsq.trans (real_inner_le_norm _ _)
    nlinarith

theorem norm_correctorClip_sub_le_two_mul {R : ℝ} (hR : 0 ≤ R) (a b : E) :
    ‖correctorClip R a - correctorClip R b‖ ≤ 2 * R := by
  calc _ ≤ ‖correctorClip R a‖ + ‖correctorClip R b‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (norm_correctorClip_le hR a) (norm_correctorClip_le hR b)
    _ = 2 * R := by ring

variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)

/-- Pointwise comparison of two corrector drift replies (exact and approximate evaluations `y*`, `y`
at the same query point): `|D(y) - D(y*)| ≤ e^{-ητ} min{(1+η)|y - y*|, 2R}`. -/
theorem norm_correctorDriftReply_sub_le (hR : 0 ≤ R) (heta : 0 < eta) (sigma : ℝ) (y y' : E) :
    ‖correctorDriftReply (ι := ι) hJ s h eta R z m stored sigma y -
        correctorDriftReply (ι := ι) hJ s h eta R z m stored sigma y'‖ ≤
      Real.exp (-eta * correctorInverseClock eta sigma) *
        min ((1 + eta) * ‖y - y'‖) (2 * R) := by
  unfold correctorDriftReply
  set c := Real.exp (-eta * correctorInverseClock eta sigma) with hc
  set g := correctorGuidingMean hJ s h eta z m stored (correctorQueryTime s eta sigma) with hg
  have hA : ‖(1 + eta) • (y - g) - (1 + eta) • (y' - g)‖ = (1 + eta) * ‖y - y'‖ := by
    rw [← smul_sub, norm_smul_of_nonneg (by linarith : 0 ≤ 1 + eta), sub_sub_sub_cancel_right]
  have hcl : ‖correctorClip R ((1 + eta) • (y - g)) - correctorClip R ((1 + eta) • (y' - g))‖ ≤
      min ((1 + eta) * ‖y - y'‖) (2 * R) :=
    le_min (hA ▸ norm_correctorClip_sub_le hR _ _) (norm_correctorClip_sub_le_two_mul hR _ _)
  rw [← smul_sub, norm_smul_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left hcl (Real.exp_pos _).le

end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
universe u v
variable {ι : Type u} {H : Type v} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore₁ : Measurable (Function.uncurry score₁))
variable (hscore₂ : Measurable (Function.uncurry score₂))

/-- **`lem:drift-comparison` for the two clipped corrector diffusions (score error step of
`prop:corrector`), in the canonical formulation.**  For two score fields `score₁` (exact) and `score₂`
(approximate), the actual corrector tilts `Q_i = auxiliaryTilt … score_i` of the labelled Brownian
reference satisfy `KL(Q₁ ‖ Q₂) = (1/4η) E_{Q₁} ∫_0^{clock(h)} |D₁ - D₂|² dσ`, where `D_i = baselineDrift`
are the clipped normalized drifts along the baseline coordinate, and `llr Q₁ Q₂` is integrable
under `Q₁`.  Both the energy and the entropy are finite because the drifts are bounded by `R`. -/
theorem corrector_two_score_kl (μ : Measure H) [IsProbabilityMeasure μ] :
    let Q₁ := auxiliaryTilt hJ s h eta R z m stored score₁ heta hh hR hz hm hp hscore₁ μ
    let Q₂ := auxiliaryTilt hJ s h eta R z m stored score₂ heta hh hR hz hm hp hscore₂ μ
    Integrable (llr Q₁ Q₂) Q₁ ∧
    klDiv Q₁ Q₂ = ENNReal.ofReal (1 / (4 * eta) * ∫ ω,
      (∫ σ in Icc 0 (correctorClock eta h),
        ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
          intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2) ∂Q₁) := by
  intro Q₁ Q₂
  have hK : 0 ≤ R / Real.sqrt (2 * eta) := div_nonneg hR (Real.sqrt_nonneg _)
  have hmain := brownianEndpointTiltedMeasure_two_tilt_kl (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R z m stored score₁)
    (brownianCoefficient hJ s h eta R z m stored score₂)
    (isProgressive_brownianCoefficient hJ s h eta R z m stored score₁ heta hh hz hm hp hscore₁)
    (isProgressive_brownianCoefficient hJ s h eta R z m stored score₂ heta hh hz hm hp hscore₂)
    hK hK (norm_brownianCoefficient_le hJ s h eta R z m stored score₁ heta hR)
    (norm_brownianCoefficient_le hJ s h eta R z m stored score₂ heta hR)
  obtain ⟨hi, hkl⟩ := hmain
  refine ⟨hi, ?_⟩
  rw [show Q₁ = brownianEndpointTiltedMeasure (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R z m stored score₁)
    (isProgressive_brownianCoefficient hJ s h eta R z m stored score₁ heta hh hz hm hp hscore₁)
    hK (norm_brownianCoefficient_le hJ s h eta R z m stored score₁ heta hR) 1 from rfl,
    show Q₂ = brownianEndpointTiltedMeasure (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R z m stored score₂)
    (isProgressive_brownianCoefficient hJ s h eta R z m stored score₂ heta hh hz hm hp hscore₂)
    hK (norm_brownianCoefficient_le hJ s h eta R z m stored score₂ heta hR) 1 from rfl, hkl]
  congr 1
  have hs : (Real.sqrt (2 * eta)) ^ 2 = 2 * eta := Real.sq_sqrt (by positivity)
  have hsne : Real.sqrt (2 * eta) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpt : ∀ ω, brownianFieldEnergy (intervalZero (fun t ω =>
      brownianCoefficient hJ s h eta R z m stored score₁ t ω -
        brownianCoefficient hJ s h eta R z m stored score₂ t ω)) ω =
      (2 * eta)⁻¹ * ∫ σ in Icc 0 (correctorClock eta h),
        ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
          intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2 := by
    intro ω
    unfold brownianFieldEnergy
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun σ hσ => ?_)
    simp only [intervalZero, dite_eq_left hσ, brownianCoefficient, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hs]
  simp only [hpt, integral_const_mul]
  ring

/-- The score error integral `F(ω) = ∫_0^{clock(h)} |D₁ - D₂|² dσ` of two corrector drifts. -/
def scoreErrorIntegral (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω : H × VectorPath 0 (correctorClock eta h) ι) : ℝ :=
  ∫ σ in Icc 0 (correctorClock eta h),
    ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
      intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2

omit [MeasurableSpace H] in
include heta hh in
theorem scoreErrorIntegral_bounds (hR' : 0 ≤ R) (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    0 ≤ scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ ω ∧
      scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ ω ≤
        (2 * R) ^ 2 * correctorClock eta h := by
  have hbd : ∀ (sc : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ),
      ‖intervalZero (baselineDrift hJ s h eta R z m stored sc) σ ω‖ ≤ R := fun sc σ =>
    intervalZero_norm_le _ hR' (fun t ω => norm_labelledDrift_le hJ s h eta R z m stored sc heta hR' t ω
      (correctorBrownianBaseline h eta t ω)) σ ω
  have hpt : ∀ σ, ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
      intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2 ≤ (2 * R) ^ 2 := by
    intro σ
    have := (norm_sub_le _ _).trans (add_le_add (hbd score₁ σ) (hbd score₂ σ))
    nlinarith [norm_nonneg (intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
      intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω)]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 (correctorClock eta h))
    (f := fun σ => ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) σ ω -
      intervalZero (baselineDrift hJ s h eta R z m stored score₂) σ ω‖ ^ 2) (C := (2 * R) ^ 2)
    (by simp) (fun σ _ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt σ)
  rw [Real.volume_real_Icc_of_le (correctorClock_nonneg heta hh), sub_zero] at hn
  unfold scoreErrorIntegral
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact hn.trans (le_of_eq (by ring))

include hz hm hp hscore₁ hscore₂ heta hh in
theorem measurable_scoreErrorIntegral :
    Measurable (scoreErrorIntegral hJ s h eta R z m stored score₁ score₂) := by
  have hmeas : ∀ (sc : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hsc : Measurable (Function.uncurry sc)),
      Measurable (fun p : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) =>
        intervalZero (baselineDrift hJ s h eta R z m stored sc) p.1 p.2) := by
    intro sc hsc
    have hΘ := measurable_intervalZero _ (measurable_process _ (correctorClock_nonneg heta hh) _
      (isProgressive_brownianCoefficient hJ s h eta R z m stored sc heta hh hz hm hp hsc))
    have e : (fun p : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) =>
        intervalZero (baselineDrift hJ s h eta R z m stored sc) p.1 p.2) =
        fun p => Real.sqrt (2 * eta) • intervalZero (brownianCoefficient hJ s h eta R z m stored sc) p.1 p.2 := by
      funext p
      exact baselineDrift_zeroExtension hJ s h eta R z m stored sc heta p.1 p.2
    rw [e]
    exact hΘ.const_smul (Real.sqrt (2 * eta))
  have hg : Measurable (fun p : ℝ × (H × VectorPath 0 (correctorClock eta h) ι) =>
      ‖intervalZero (baselineDrift hJ s h eta R z m stored score₁) p.1 p.2 -
        intervalZero (baselineDrift hJ s h eta R z m stored score₂) p.1 p.2‖ ^ 2) :=
    (((hmeas score₁ hscore₁).sub (hmeas score₂ hscore₂)).norm).pow_const 2
  exact (hg.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Icc 0 (correctorClock eta h)))).measurable

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
