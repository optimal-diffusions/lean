import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Claim A, "clipping is harmless": the moment estimates (analytic part)

In the proof of `prop:corrector`, the energy of the clipped part of the exact drift under the exact clipped
law is estimated through the Gaussian reference law `G` as

`E_{P*_clip} ∫ (|g| - R)_+² du = E_G[ℰ ∫ (|g| - R)_+² du] ≤ (E_G ℰ²)^{1/2} (E_G ...)`,

with `E_G ℰ² ≤ e^{R²h/(2η)}` (exponential martingale with doubled integrand) and the Markov bound
`E_G (|g|-R)_+⁴ ≤ R⁴ 4^{-p}` from `‖g(u, Z̃^G_u)‖_{L^p} ≤ R/4` (`prop:remaining-drift`).  This module proves the
estimate on an abstract probability space `(Ω₀, G)` with a density `Z`, a jointly measurable family of
non-negative drift norms `X(σ, ω)`, and a damping weight `w ∈ [0,1]` (the factor `e^{-ητ}` of the corrector
drift in the clock coordinate `σ`).  All integrals are extended non-negative (`lintegral`), so that no
integrability is assumed.

* `markov_fourth_moment` : `E (X-R)_+⁴ ≤ R⁴ 4^{-p}` from `E X^p ≤ (R/4)^p`, `p ≥ 4`;
* `lintegral_mul_le_sqrt_mul_sqrt` : Cauchy–Schwarz for `lintegral`;
* `clipping_energy_bound` : `E_G[Z · ∫_0^T (w (X-R)_+)² dσ] ≤ T √B R² 2^{-p}` when `E_G Z² ≤ B`.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Clipping

/-- Markov-type tail bound: `E (X-R)_+⁴ ≤ R⁴ 4^{-p}` when `E X^p ≤ (R/4)^p` and `p ≥ 4`. -/
theorem markov_fourth_moment {Ω₀ : Type*} [MeasurableSpace Ω₀] (G : Measure Ω₀) (X : Ω₀ → ℝ)
    (hX0 : ∀ ω, 0 ≤ X ω) {R p : ℝ} (hR : 0 < R) (hp : 4 ≤ p)
    (hmom : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ p) ∂G ≤ ENNReal.ofReal ((R / 4) ^ p)) :
    ∫⁻ ω, ENNReal.ofReal ((max (X ω - R) 0) ^ 4) ∂G ≤ ENNReal.ofReal (R ^ 4 * (4 ^ p)⁻¹) := by
  have hpt : ∀ ω, (max (X ω - R) 0) ^ 4 ≤ R ^ (4 - p) * (X ω) ^ p := by
    intro ω
    by_cases hx : X ω ≤ R
    · have : max (X ω - R) 0 = 0 := max_eq_right (by linarith)
      rw [this]
      have : 0 ≤ R ^ (4 - p) * (X ω) ^ p :=
        mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (hX0 ω) _)
      simpa using this
    · push Not at hx
      have hxpos : 0 < X ω := hR.trans hx
      have h1 : max (X ω - R) 0 = X ω - R := max_eq_left (by linarith)
      rw [h1]
      have h2 : (X ω - R) ^ 4 ≤ (X ω) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h3 : (X ω) ^ (4 : ℝ) = (X ω) ^ p * (X ω) ^ (4 - p) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have h4 : (X ω) ^ (4 - p) ≤ R ^ (4 - p) :=
        Real.rpow_le_rpow_of_nonpos hR hx.le (by linarith)
      calc (X ω - R) ^ 4 ≤ (X ω) ^ 4 := h2
        _ = (X ω) ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ = (X ω) ^ p * (X ω) ^ (4 - p) := h3
        _ ≤ (X ω) ^ p * R ^ (4 - p) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (hX0 ω) _)
        _ = R ^ (4 - p) * (X ω) ^ p := by ring
  have e : R ^ (4 - p) * (R / 4) ^ p = R ^ 4 * (4 ^ p)⁻¹ := by
    rw [Real.div_rpow hR.le (by norm_num), div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hR]
    have h4 : 4 - p + p = (4 : ℝ) := by ring
    rw [h4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ∫⁻ ω, ENNReal.ofReal ((max (X ω - R) 0) ^ 4) ∂G
      ≤ ∫⁻ ω, ENNReal.ofReal (R ^ (4 - p)) * ENNReal.ofReal ((X ω) ^ p) ∂G := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (R ^ (4 - p)) * ∫⁻ ω, ENNReal.ofReal ((X ω) ^ p) ∂G :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (R ^ (4 - p)) * ENNReal.ofReal ((R / 4) ^ p) := by gcongr
    _ = ENNReal.ofReal (R ^ 4 * (4 ^ p)⁻¹) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), e]

/-- Cauchy–Schwarz for extended integrals of non-negative functions:
`E[ab] ≤ √A √B` if `E a² ≤ A`, `E b² ≤ B` (`A, B > 0`). -/
theorem lintegral_mul_le_sqrt_mul_sqrt {Ω₀ : Type*} [MeasurableSpace Ω₀] (G : Measure Ω₀)
    (a b : Ω₀ → ℝ) (ha : Measurable a) (ha0 : ∀ ω, 0 ≤ a ω) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h1 : ∫⁻ ω, ENNReal.ofReal (a ω ^ 2) ∂G ≤ ENNReal.ofReal A)
    (h2 : ∫⁻ ω, ENNReal.ofReal (b ω ^ 2) ∂G ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (a ω) * ENNReal.ofReal (b ω) ∂G ≤ ENNReal.ofReal (Real.sqrt A * Real.sqrt B) := by
  set l : ℝ := Real.sqrt B / Real.sqrt A with hl
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hlpos : 0 < l := div_pos hsB hsA
  have hpt : ∀ ω, a ω * b ω ≤ l / 2 * (a ω ^ 2) + 1 / (2 * l) * (b ω ^ 2) := by
    intro ω
    have : 0 ≤ (l * a ω - b ω) ^ 2 := sq_nonneg _
    have hl0 : l ≠ 0 := hlpos.ne'
    have e : l / 2 * (a ω ^ 2) + 1 / (2 * l) * (b ω ^ 2) - a ω * b ω =
        (l * a ω - b ω) ^ 2 / (2 * l) := by field_simp; ring
    have : 0 ≤ (l * a ω - b ω) ^ 2 / (2 * l) := by positivity
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (a ω) * ENNReal.ofReal (b ω) ∂G
      ≤ ∫⁻ ω, (ENNReal.ofReal (l / 2) * ENNReal.ofReal (a ω ^ 2) +
          ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal (b ω ^ 2)) ∂G := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (ha0 ω), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ ENNReal.ofReal (l / 2) * ENNReal.ofReal A + ENNReal.ofReal (1 / (2 * l)) * ENNReal.ofReal B := by
        rw [lintegral_add_left' (((ha.pow_const 2).ennreal_ofReal).const_mul _).aemeasurable, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal (Real.sqrt A * Real.sqrt B) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hl]
        field_simp
        rw [Real.sq_sqrt hB.le, Real.sq_sqrt hA.le]; ring

/-- **Clipping energy bound.**  Let `G` be a probability measure, `Z ≥ 0` a density with `E_G Z² ≤ B`, and
`X(σ,ω) ≥ 0` jointly measurable with `E_G X(σ,·)^p ≤ (R/4)^p` for `σ ∈ (0,T]` (`p ≥ 4`, `R > 0`).  For the
weights `0 ≤ w ≤ 1`,
`E_G[ Z · ∫_0^T (w(σ)(X(σ,·)-R)_+)² dσ ] ≤ T √B R² 2^{-p}`. -/
theorem clipping_energy_bound {Ω₀ : Type*} [MeasurableSpace Ω₀] (G : Measure Ω₀) [IsProbabilityMeasure G]
    (Z : Ω₀ → ℝ) (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {B T R p : ℝ} (hB : 0 < B)
    (hZ2 : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂G ≤ ENNReal.ofReal B)
    (X : ℝ × Ω₀ → ℝ) (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q) (w : ℝ → ℝ) (hw : Measurable w)
    (hw01 : ∀ σ ∈ Ioc 0 T, 0 ≤ w σ ∧ w σ ≤ 1) (hR : 0 < R) (hp : 4 ≤ p)
    (hmom : ∀ σ ∈ Ioc 0 T, ∫⁻ ω, ENNReal.ofReal ((X (σ, ω)) ^ p) ∂G ≤ ENNReal.ofReal ((R / 4) ^ p)) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) *
        (∫⁻ σ in Icc 0 T, ENNReal.ofReal ((w σ * max (X (σ, ω) - R) 0) ^ 2)) ∂G ≤
      ENNReal.ofReal (T * (Real.sqrt B * (R ^ 2 * (2 ^ p)⁻¹))) := by
  set e : ℝ × Ω₀ → ℝ := fun q => w q.1 * max (X q - R) 0 with he
  have hem : Measurable e := (hw.comp measurable_fst).mul ((hX.sub_const R).max measurable_const)
  have hZ'm : Measurable (fun q : ℝ × Ω₀ => ENNReal.ofReal (Z q.2)) := hZm.ennreal_ofReal.comp measurable_snd
  have hF : Measurable (fun q : ℝ × Ω₀ => ENNReal.ofReal (e q ^ 2)) := (hem.pow_const 2).ennreal_ofReal
  -- Tonelli
  have htonelli : ∫⁻ ω, ENNReal.ofReal (Z ω) * (∫⁻ σ in Icc 0 T, ENNReal.ofReal (e (σ, ω) ^ 2)) ∂G =
      ∫⁻ σ in Icc 0 T, ∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (e (σ, ω) ^ 2) ∂G := by
    have h1 : ∀ ω, ENNReal.ofReal (Z ω) * ∫⁻ σ in Icc 0 T, ENNReal.ofReal (e (σ, ω) ^ 2) =
        ∫⁻ σ in Icc 0 T, ENNReal.ofReal (Z ω) * ENNReal.ofReal (e (σ, ω) ^ 2) := fun ω =>
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    simp_rw [h1]
    rw [lintegral_lintegral_swap]
    exact ((hZ'm.mul hF).comp (measurable_swap)).aemeasurable
  have hσ : ∀ σ ∈ Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (e (σ, ω) ^ 2) ∂G ≤
      ENNReal.ofReal (Real.sqrt B * (R ^ 2 * (2 ^ p)⁻¹)) := by
    intro σ hσ
    have hX4 := markov_fourth_moment G (fun ω => X (σ, ω)) (fun ω => hX0 _) hR hp (hmom σ hσ)
    -- `e² ≤ ((X - R)_+)²` since `w ≤ 1`
    have hb2 : ∫⁻ ω, ENNReal.ofReal ((e (σ, ω) ^ 2) ^ 2) ∂G ≤
        ENNReal.ofReal (R ^ 4 * (4 ^ p)⁻¹) := by
      refine le_trans (lintegral_mono fun ω => ?_) hX4
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0 ≤ max (X (σ, ω) - R) 0 := le_max_right _ _
      have hw' := hw01 σ hσ
      calc (e (σ, ω) ^ 2) ^ 2 = (w σ * max (X (σ, ω) - R) 0) ^ 4 := by simp only [he]; ring
        _ ≤ (1 * max (X (σ, ω) - R) 0) ^ 4 :=
            pow_le_pow_left₀ (mul_nonneg hw'.1 h0) (mul_le_mul_of_nonneg_right hw'.2 h0) 4
        _ = (max (X (σ, ω) - R) 0) ^ 4 := by ring
    have hBb : 0 < R ^ 4 * (4 ^ p)⁻¹ := by positivity
    have := lintegral_mul_le_sqrt_mul_sqrt G Z (fun ω => e (σ, ω) ^ 2) hZm hZ0 hB hBb hZ2 hb2
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    congr 1
    have e1 : Real.sqrt (R ^ 4 * (4 ^ p)⁻¹) = R ^ 2 * (2 ^ p)⁻¹ := by
      rw [show R ^ 4 * (4 ^ p)⁻¹ = (R ^ 2 * (2 ^ p)⁻¹) ^ 2 by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast (2 ^ p), ← Real.rpow_mul (by norm_num)]
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num; ring_nf]
      exact Real.sqrt_sq (by positivity)
    rw [e1]
  calc ∫⁻ ω, ENNReal.ofReal (Z ω) *
        (∫⁻ σ in Icc 0 T, ENNReal.ofReal ((w σ * max (X (σ, ω) - R) 0) ^ 2)) ∂G
      = ∫⁻ σ in Icc 0 T, ∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (e (σ, ω) ^ 2) ∂G := htonelli
    _ ≤ ∫⁻ σ in Icc 0 T, ENNReal.ofReal (Real.sqrt B * (R ^ 2 * (2 ^ p)⁻¹)) := by
        have hae : ∀ᵐ σ ∂(volume.restrict (Icc (0 : ℝ) T)), σ ∈ Ioc (0 : ℝ) T := by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact ae_restrict_mem measurableSet_Ioc
        exact lintegral_mono_ae (hae.mono fun σ hσ' => hσ σ hσ')
    _ = ENNReal.ofReal (T * (Real.sqrt B * (R ^ 2 * (2 ^ p)⁻¹))) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]

end SqrtDiffusion.Algorithm.V3Clipping
