import SqrtDiffusion.Parameters.RetainedCalibrationCounts

/-! # Power-of-`𝔏₂` margins of the retained schedule: geometry, precision, corrector, fine steps

Appendix `app:parameters` of `main_upper_v2.tex` verifies each of its finitely many relations
`≪_log` "by comparing powers of `𝔏₂`".  Here each relation is a theorem about the
`ReferenceSchedule` `p` at every interval `0 < h ≤ h_c`, under `RetainedCalibration c A`:

* the *exact* power-of-`𝔏₂` bound is `RetainedCalibrationScales.lean`;
* the *loss* `≲_log` is the explicit factor `Kl 𝔏₁^ml` of `RetainedAnalysis`;
* the conclusion is `Kl 𝔏₁^ml · X ≤ θ / 𝔏₂^{e'}` (or `≤ θ`, `≤ θ E_h`, ...), where `θ ≤ 1/4`
  is the required smallness (`≪`).

## Consumers (labels of `main_upper_v2.tex`)

| theorem | manuscript relation | consumer |
| --- | --- | --- |
| `retainedCal_loss_h_mul_tolerance` | `h L_h ≪_log 𝔏₂⁻¹` | `lem:posterior-interpolation` (smallness of `J_*`; take `θ ≤` the KL threshold), `lem:picard-contraction` (Jacobian deviation `≲ 𝔏₂⁻¹`), `lem:euler-density`, `lem:perturbed-euler-density`, `lem:scaled-coefficient-bounds` |
| `retainedCal_loss_h_sq_mul_d2` | `h² 𝔡₂ ≪_log 𝔏₂⁻¹` | same (density distortion `h²𝔡₂ + (hL_h)² ≲ 1`), injectivity (`app:scaled-coefficients-injectivity`) |
| `retainedCal_loss_sqrt` | `𝔏₂^{-1/2} ≪_log 1` | `lem:posterior-interpolation` |
| `retainedCal_mixed_time_margin` | `eq:mixed-time-margin` | `lem:mixed-time` |
| `retainedCal_loss_precision_*` | `√a_h L_h ≪_log E_h`, `h E_h ≪_log √a_h`, `𝔡₂(hE_h)² ≪_log 1`, `E_h ≪_log ε_h`, `a_h𝔏₁²𝔡₂ ≪ 1`, `hE_h√𝔡₂ ≪ 1` | `eq:estimate-accuracy`, `lem:approx-estimates`, `lem:shift` (displacement `|Δ|√𝔡₂ ≪ 1`), `lem:covariance-test`, `lem:mixed-time`, `lem:equal-time-test`, `lem:propagation`, `lem:fine-propagation` |
| `retainedCal_loss_hE_sqrt_tolerance`, `retainedCal_loss_h_sq_E_sqrt_d2` | `hE_h√(L_h/𝔏₂) ≤ 𝔏₂⁻⁵`, `h²E_h√𝔡₂ ≤ 𝔏₂⁻⁶` | `eq:kl-shift`, `lem:computed-neighborhood` |
| `retainedCal_anchor_*`, `retainedCal_loss_Omega_*`, `retainedCal_loss_eta_mul_Omega` | guiding-trajectory hypotheses `R² ≥ C(K₀+p)`, `Ω_h+Cε_h ≤ R`, `ηhpR² ≤ c`, `η Ω_h ≪ ε_h` (`eq:coarse-guiding-margin`, `eq:fine-guiding-margin`) | `prop:guiding-trajectory`, `lem:guide-without-lag`, `lem:corrector-error` |
| `retainedCal_clip_*` | `R_h²h/η ≪ 1`, lower bound of `R_h` | `prop:guiding-trajectory`(ii), Section 4.2 requirements on `R_h` |
| `retainedCal_loss_fine_*` | fine-interval relations of "Reverse SDE step" | `lem:fine-residual`, `lem:fine-propagation`, `prop:predictor-certificate` |
| `retainedCal_kappa_*` | `κ_Pic ≤ 1/4` for `ρ_J` (with `log(J+1)`) and `ρ_*` (with `J²`), coarse and fine | `lem:picard-contraction`(b), `lem:fine-residual`, `lem:picard-error-stability` |

No analysis lemma is assumed: the free constants `Kl, ml, θ, ...` of `RetainedAnalysis` are
universally quantified inputs, and nothing about the schedule is a hypothesis.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace Common
variable (p : Common) (A : RetainedAnalysis)

/-- Every loss coefficient `K ≤ 16 (Kl²+1)(C₀+1)²` satisfies `K ≤ (θ/2) 𝔏₁`. -/
theorem retainedCal_K_main (hc : RetainedCalibration p.constants A) {K : ℝ}
    (hK : K ≤ 16 * (A.Kl ^ 2 + 1) * (p.constants.C0 + 1) ^ 2) : K ≤ (A.θ / 2) * p.L1 := by
  apply p.retainedCal_K_le A hc
  unfold retainedKmaster
  have : 0 ≤ 4 * p.constants.Cclip ^ 2 := by positivity
  have : 0 ≤ 2 * A.Kest * A.Cest * p.constants.C0 := by
    have := A.Kest_nonneg; have := A.Cest_pos; have := p.constants.one_le_C0; positivity
  linarith

theorem retainedCal_K_main_θ (hc : RetainedCalibration p.constants A) {K : ℝ}
    (hK : K ≤ 16 * (A.Kl ^ 2 + 1) * (p.constants.C0 + 1) ^ 2) : K ≤ A.θ * p.L1 := by
  have := p.retainedCal_K_main A hc hK
  have := A.θ_pos
  have := p.L1_pos
  nlinarith

theorem retainedCal_Kl_main : A.Kl ≤ 16 * (A.Kl ^ 2 + 1) * (p.constants.C0 + 1) ^ 2 := by
  have := A.one_le_Kl
  have h0 := p.constants.one_le_C0
  have h1 : 1 ≤ (p.constants.C0 + 1) ^ 2 := by nlinarith
  have h2 : A.Kl ≤ A.Kl ^ 2 + 1 := by nlinarith [sq_nonneg (A.Kl - 1)]
  nlinarith

theorem retainedCal_Kl_le (hc : RetainedCalibration p.constants A) : A.Kl ≤ (A.θ / 2) * p.L1 :=
  p.retainedCal_K_main A hc (p.retainedCal_Kl_main A)

theorem retainedCal_Kl_le_θ (hc : RetainedCalibration p.constants A) : A.Kl ≤ A.θ * p.L1 := by
  have := p.retainedCal_Kl_le A hc
  have := p.L1_pos
  have := A.θ_pos
  nlinarith

/-- The loss `Kl 𝔏₁^ml` is at least one. -/
theorem retainedCal_one_le_loss : 1 ≤ A.Kl * p.L1 ^ A.ml := by
  have := A.one_le_Kl
  have : 1 ≤ p.L1 ^ A.ml := one_le_pow₀ p.one_lt_L1.le
  nlinarith

end Common

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

/-! ### Coarse geometry and the tests -/

/-- **`h L_h ≪_log 𝔏₂⁻¹`** (`h L_h = 𝔏₂⁻⁴` on coarse intervals, `≤ 𝔏₂⁻⁴` on all). -/
theorem retainedCal_loss_h_mul_tolerance (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h) ≤ A.θ / p.common.L2 := by
  have hX := p.step_mul_tolerance_le hh
  have := p.common.retainedCal_absorb_pow (X := h * p.tolerance h) (K := A.Kl) (θ := A.θ)
    (e := 3) (e' := 1) (m := A.ml) (mul_nonneg hh.le (p.tolerance_pos h).le) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  rwa [pow_one] at this

/-- **`h² 𝔡₂ ≪_log 𝔏₂⁻¹`**. -/
theorem retainedCal_loss_h_sq_mul_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (h ^ 2 * p.common.d2) ≤ A.θ / p.common.L2 := by
  have hX := p.retainedCal_h_sq_mul_d2_le hh.le hhi
  have := p.common.retainedCal_absorb_pow (X := h ^ 2 * p.common.d2) (K := A.Kl) (θ := A.θ)
    (e := 12) (e' := 1) (m := A.ml) (by have := p.common.d2_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  rwa [pow_one] at this

/-- **`𝔏₂^{-1/2} ≪_log 1`**: `Kl 𝔏₁^ml ≤ θ √𝔏₂`. -/
theorem retainedCal_loss_sqrt (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) : A.Kl * p.common.L1 ^ A.ml ≤ A.θ * Real.sqrt p.common.L2 :=
  p.common.retainedCal_absorb_sqrt (K := A.Kl) (θ := A.θ) (m := A.ml) A.θ_pos
    (by have := p.common.retainedCal_CL2_ge A hc; omega) (p.common.retainedCal_Kl_le_θ A hc)

/-- **`eq:mixed-time-margin`**: `𝔏₁ h L_h + h²𝔡₂ ≪ 𝔏₂⁻¹`, with the generic loss in front
(`𝔏₁ h L_h + h² 𝔡₂ ≤ 𝔏₁ 𝔏₂⁻⁴ + 𝔏₂⁻¹³`). -/
theorem retainedCal_mixed_time_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.L1 * (h * p.tolerance h) + h ^ 2 * p.common.d2) ≤
      A.θ / p.common.L2 := by
  have hX1 := p.step_mul_tolerance_le hh
  have hX2 := p.retainedCal_h_sq_mul_d2_le hh.le hhi
  have hL1 := p.common.L1_pos
  have hcl := p.common.retainedCal_CL2_ge A hc
  have hK := p.common.retainedCal_K_main A hc (p.common.retainedCal_Kl_main A)
  have e1 := p.common.retainedCal_absorb_pow (X := h * p.tolerance h) (K := A.Kl) (θ := A.θ / 2)
    (e := 3) (e' := 1) (m := A.ml + 1) (mul_nonneg hh.le (p.tolerance_pos h).le) hX1
    (by omega) (by linarith [A.θ_pos]) hK
  have e2 := p.common.retainedCal_absorb_pow (X := h ^ 2 * p.common.d2) (K := A.Kl) (θ := A.θ / 2)
    (e := 12) (e' := 1) (m := A.ml) (by have := p.common.d2_pos; positivity) hX2
    (by omega) (by linarith [A.θ_pos]) hK
  rw [pow_one] at e1 e2
  calc A.Kl * p.common.L1 ^ A.ml * (p.common.L1 * (h * p.tolerance h) + h ^ 2 * p.common.d2)
      = A.Kl * p.common.L1 ^ (A.ml + 1) * (h * p.tolerance h) +
        A.Kl * p.common.L1 ^ A.ml * (h ^ 2 * p.common.d2) := by ring
    _ ≤ A.θ / 2 / p.common.L2 + A.θ / 2 / p.common.L2 := add_le_add e1 e2
    _ = A.θ / p.common.L2 := by ring

/-- The prescribed score error bound `eq:prescribed-score-error`: `c_cov √a_h L_h = c_cov E_h/𝔏₂`. -/
theorem retainedCal_prescribed_score_error (p : ReferenceSchedule c data) (ccov : ℝ) (h : ℝ) :
    ccov * (Real.sqrt (p.precision h) * p.tolerance h) = ccov * p.retainedCalE h / p.common.L2 := by
  rw [p.retainedCal_sqrt_precision_mul_tolerance h]; ring

/-- `1 ≤ L ≤ 𝔡₂` for the tolerance `L = L_h` (hypotheses of `lem:covariance-test`,
`lem:mixed-time`). -/
theorem retainedCal_tolerance_range (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    1 ≤ p.tolerance h ∧ p.tolerance h ≤ p.common.d2 :=
  ⟨p.retainedCal_one_le_tolerance hhi, p.retainedCal_tolerance_le_d2 h⟩

/-! ### Precision and estimate errors -/

/-- `√a_h L_h ≪_log E_h` (the exact relation is `√a_h L_h = E_h/𝔏₂`). -/
theorem retainedCal_loss_precision_sqrt_tolerance (p : ReferenceSchedule c data)
    (A : RetainedAnalysis) (hc : RetainedCalibration c A) (h : ℝ) :
    A.Kl * p.common.L1 ^ A.ml * (Real.sqrt (p.precision h) * p.tolerance h) ≤
      A.θ * p.retainedCalE h := by
  rw [p.retainedCal_sqrt_precision_mul_tolerance h]
  have := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := A.Kl) (θ := A.θ) (e := 1)
    (m := A.ml) (by have := p.common.L2_pos; positivity) (by simp)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  have hE := p.retainedCal_E_nonneg h
  calc A.Kl * p.common.L1 ^ A.ml * (p.retainedCalE h / p.common.L2)
      = p.retainedCalE h * (A.Kl * p.common.L1 ^ A.ml * (1 / p.common.L2)) := by ring
    _ ≤ p.retainedCalE h * A.θ := mul_le_mul_of_nonneg_left this hE
    _ = _ := by ring

/-- `h E_h ≪_log √a_h` (the exact bound is `h E_h ≤ √a_h/𝔏₂³`). -/
theorem retainedCal_loss_h_mul_E (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 ≤ h) :
    A.Kl * p.common.L1 ^ A.ml * (h * p.retainedCalE h) ≤ A.θ * Real.sqrt (p.precision h) := by
  have h1 := p.retainedCal_h_mul_E_le hh
  have := p.common.retainedCal_absorb (X := 1 / p.common.L2 ^ 3) (K := A.Kl) (θ := A.θ) (e := 3)
    (m := A.ml) (by have := p.common.L2_pos; positivity) le_rfl
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  have hs := Real.sqrt_nonneg (p.precision h)
  have hK : 0 ≤ A.Kl * p.common.L1 ^ A.ml := by
    have := p.common.retainedCal_one_le_loss A; linarith
  calc A.Kl * p.common.L1 ^ A.ml * (h * p.retainedCalE h)
      ≤ A.Kl * p.common.L1 ^ A.ml * (Real.sqrt (p.precision h) / p.common.L2 ^ 3) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ = Real.sqrt (p.precision h) * (A.Kl * p.common.L1 ^ A.ml * (1 / p.common.L2 ^ 3)) := by ring
    _ ≤ Real.sqrt (p.precision h) * A.θ := mul_le_mul_of_nonneg_left this hs
    _ = _ := by ring

/-- `𝔡₂ (h E_h)² ≪_log 1`. -/
theorem retainedCal_loss_d2_mul_hE_sq (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.d2 * (h * p.retainedCalE h) ^ 2) ≤ A.θ := by
  have := p.common.retainedCal_absorb (X := p.common.d2 * (h * p.retainedCalE h) ^ 2) (K := A.Kl)
    (θ := A.θ) (e := 13) (m := A.ml) (by have := p.common.d2_pos; positivity)
    (p.retainedCal_d2_mul_hE_sq_le hh hhi)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  exact this

/-- The displacement condition of `lem:shift`: a displacement `Δ` with `|Δ| ≤ Kl 𝔏₁^ml h E_h`
(Lemma `lem:fine-propagation`) satisfies `|Δ| √𝔡₂ ≪ 1`:
`Kl 𝔏₁^ml · h E_h √𝔡₂ ≤ θ`. -/
theorem retainedCal_loss_hE_sqrt_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (h * p.retainedCalE h * Real.sqrt p.common.d2) ≤ A.θ := by
  have hL := p.common.L2_pos
  have hd := p.common.d2_pos
  have hE := p.retainedCal_E_nonneg h
  have hX : h * p.retainedCalE h * Real.sqrt p.common.d2 ≤ 1 / p.common.L2 ^ 6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd.le]
    have h1 := p.retainedCal_d2_mul_hE_sq_le hh.le hhi
    have hL13 : 1 / p.common.L2 ^ 13 ≤ (1 / p.common.L2 ^ 6) ^ 2 := by
      rw [div_pow, ← pow_mul, one_pow]
      exact one_div_le_one_div_of_le (pow_pos hL _)
        (pow_le_pow_right₀ p.common.one_lt_L2.le (by decide))
    calc (h * p.retainedCalE h) ^ 2 * p.common.d2 = p.common.d2 * (h * p.retainedCalE h) ^ 2 := by
          ring
      _ ≤ _ := h1.trans hL13
  exact p.common.retainedCal_absorb (X := h * p.retainedCalE h * Real.sqrt p.common.d2)
    (K := A.Kl) (θ := A.θ) (e := 6) (m := A.ml) (by positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos (p.common.retainedCal_Kl_le_θ A hc)

/-- `E_h ≪_log ε_h`. -/
theorem retainedCal_loss_E_le_epsilon (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) (h : ℝ) :
    A.Kl * p.common.L1 ^ A.ml * p.retainedCalE h ≤ A.θ * p.epsilon h := by
  have hE := p.retainedCal_E_le h
  have hε := p.epsilon_pos h
  have := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := A.Kl) (θ := A.θ) (e := 1)
    (m := A.ml) (by have := p.common.L2_pos; positivity) (by simp)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  have hK : 0 ≤ A.Kl * p.common.L1 ^ A.ml := by
    have := p.common.retainedCal_one_le_loss A; linarith
  calc A.Kl * p.common.L1 ^ A.ml * p.retainedCalE h
      ≤ A.Kl * p.common.L1 ^ A.ml * (p.epsilon h / p.common.L2) := mul_le_mul_of_nonneg_left hE hK
    _ = p.epsilon h * (A.Kl * p.common.L1 ^ A.ml * (1 / p.common.L2)) := by ring
    _ ≤ p.epsilon h * A.θ := mul_le_mul_of_nonneg_left this hε.le
    _ = _ := by ring

/-- `a_h 𝔏₁² 𝔡₂ ≪ 1` (the hypothesis `a p² 𝔡₂ ≪ 1` of `lem:covariance-test`, `lem:mixed-time`;
also `a p 𝔡₂ ≤ c` of `lem:matched-mean`). -/
theorem retainedCal_loss_precision_L1_sq_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.precision h * p.common.L1 ^ 2 * p.common.d2) ≤
      A.θ / p.common.L2 := by
  have hX := p.retainedCal_precision_mul_d2_le hhi
  have hp := p.precision_pos h
  have := p.common.retainedCal_absorb_pow (X := p.precision h * p.common.d2) (K := A.Kl)
    (θ := A.θ) (e := 4) (e' := 1) (m := A.ml + 2) (by have := p.common.d2_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  rw [pow_one] at this
  calc A.Kl * p.common.L1 ^ A.ml * (p.precision h * p.common.L1 ^ 2 * p.common.d2)
      = A.Kl * p.common.L1 ^ (A.ml + 2) * (p.precision h * p.common.d2) := by ring
    _ ≤ _ := this

/-- `h E_h √(L_h/𝔏₂) ≪ 𝔏₂⁻¹`: the margin of `eq:kl-shift`. -/
theorem retainedCal_loss_hE_sqrt_tolerance (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    A.Kl * p.common.L1 ^ A.ml * (h * p.retainedCalE h * Real.sqrt (p.tolerance h / p.common.L2)) ≤
      A.θ / p.common.L2 := by
  have hX := p.retainedCal_hE_sqrt_tolerance_le hh
  have := p.common.retainedCal_absorb_pow
    (X := h * p.retainedCalE h * Real.sqrt (p.tolerance h / p.common.L2)) (K := A.Kl) (θ := A.θ)
    (e := 5) (e' := 1) (m := A.ml)
    (by have := p.retainedCal_E_nonneg h; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  rwa [pow_one] at this

/-- `h² E_h √𝔡₂ ≪ 𝔏₂⁻¹`: the margin of `lem:computed-neighborhood`. -/
theorem retainedCal_loss_h_sq_E_sqrt_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (h ^ 2 * p.retainedCalE h * Real.sqrt p.common.d2) ≤
      A.θ / p.common.L2 := by
  have hX := p.retainedCal_h_sq_E_sqrt_d2_le hh hhi
  have := p.common.retainedCal_absorb_pow
    (X := h ^ 2 * p.retainedCalE h * Real.sqrt p.common.d2) (K := A.Kl) (θ := A.θ)
    (e := 5) (e' := 1) (m := A.ml)
    (by have := p.retainedCal_E_nonneg h; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  rwa [pow_one] at this

/-! ### The reverse SDE step (`prop:guiding-trajectory`, `lem:guide-without-lag`) -/

/-- `p = 𝔏₁ ≥ 8` and `η ≤ 1/2` (hypotheses of `prop:guiding-trajectory`), `h ≤ 1`. -/
theorem retainedCal_guiding_ranges (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hhi : h ≤ p.hC) :
    8 ≤ p.common.L1 ∧ p.eta ≤ 1 / 2 ∧ h ≤ 1 := by
  have h1 := p.common.retainedCal_hundred_le_L1 A hc
  have h2 := p.common.retainedCal_sixteen_le_L2 A hc
  have h3 := p.retainedCal_eta_le_inv_L2
  refine ⟨by linarith, ?_, hhi.trans p.retainedCal_hC_le_one⟩
  refine h3.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem retainedCal_anchorRadius_sq (p : ReferenceSchedule c data) :
    p.common.anchorRadius ^ 2 = p.common.d2 := Real.sq_sqrt p.common.d2_pos.le

/-- **`R² = 𝔡₂ ≥ C(K₀ + 𝔏₁)`** with `K₀ ≲_log 𝔡₁`, i.e. `K₀ ≤ Kl 𝔏₁^ml 𝔡₁`
(`prop:predictor-certificate`(i), `prop:guiding-trajectory`):
`Kl (Kl 𝔏₁^ml 𝔡₁ + 𝔏₁) ≤ θ 𝔡₂`. -/
theorem retainedCal_anchor_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) :
    A.Kl * (A.Kl * p.common.L1 ^ A.ml * p.common.d1 + p.common.L1) ≤ A.θ * p.common.d2 := by
  have hKl := A.one_le_Kl
  have hd1 := p.common.d1_pos
  have hL1 := p.common.L1_pos
  have hpow : 1 ≤ p.common.L1 ^ A.ml := one_le_pow₀ p.common.one_lt_L1.le
  have hL1d1 : p.common.L1 ≤ p.common.d1 := by
    have := data.one_le_dstar
    change p.common.L1 ≤ data.dstar + p.common.L1
    linarith
  have hK : 2 * A.Kl ^ 2 ≤ 16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have h1 : 1 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have : 0 ≤ A.Kl ^ 2 + 1 := by positivity
    nlinarith
  have habs := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := 2 * A.Kl ^ 2) (θ := A.θ)
    (e := 1) (m := A.ml) (by have := p.common.L2_pos; positivity) (by simp)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_K_main_θ A hc hK)
  have hL2 := p.common.L2_pos
  have h1 : 2 * A.Kl ^ 2 * p.common.L1 ^ A.ml ≤ A.θ * p.common.L2 := by
    have := mul_le_mul_of_nonneg_right habs hL2.le
    calc 2 * A.Kl ^ 2 * p.common.L1 ^ A.ml = 2 * A.Kl ^ 2 * p.common.L1 ^ A.ml * (1 / p.common.L2) *
          p.common.L2 := by field_simp
      _ ≤ A.θ * p.common.L2 := this
  have h2 : p.common.L1 ≤ p.common.L1 ^ A.ml * p.common.d1 := by nlinarith
  have hd2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  calc A.Kl * (A.Kl * p.common.L1 ^ A.ml * p.common.d1 + p.common.L1)
      ≤ A.Kl * (A.Kl * p.common.L1 ^ A.ml * p.common.d1 + p.common.L1 ^ A.ml * p.common.d1) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ ≤ 2 * A.Kl ^ 2 * p.common.L1 ^ A.ml * p.common.d1 := by
        have : 0 ≤ A.Kl * p.common.L1 ^ A.ml * p.common.d1 := by positivity
        nlinarith
    _ ≤ A.θ * p.common.L2 * p.common.d1 := mul_le_mul_of_nonneg_right h1 hd1.le
    _ = A.θ * p.common.d2 := by rw [hd2]; ring

/-- **`Ω_h + C ε_h ≤ R = √𝔡₂`, with a loss** (the hypothesis `Ω + ε_res ≤ R` of
`prop:guiding-trajectory`, with `ε_res = Kl ε_h`):
`Kl 𝔏₁^ml (Ω_h + Kl ε_h) ≤ θ √𝔡₂` on every interval. -/
theorem retainedCal_loss_Omega (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.retainedCalOmega A.COmega h + A.Kl * p.epsilon h) ≤
      A.θ * Real.sqrt p.common.d2 := by
  have hKl := A.one_le_Kl
  have hd := p.common.d2_pos
  have hL := p.common.L2_pos
  have hΩ := p.retainedCal_Omega_le A.COmega hh hhi
  have hε := p.retainedCal_epsilon_le_sqrt_d2_div_L2 h
  have hT0 : Real.sqrt (p.common.d2 / p.common.L2) = Real.sqrt p.common.d2 / Real.sqrt p.common.L2 :=
    Real.sqrt_div hd.le _
  have hpowC : 1 ≤ p.common.L1 ^ A.COmega := one_le_pow₀ p.common.one_lt_L1.le
  have hs := Real.sqrt_pos.2 hL
  set T0 := Real.sqrt (p.common.d2 / p.common.L2) with hT0def
  have hT0nn : 0 ≤ T0 := Real.sqrt_nonneg _
  have hK : A.Kl * (3 + A.Kl) ≤ 16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have h1 : 1 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have : 0 ≤ A.Kl ^ 2 + 1 := by positivity
    nlinarith
  have habs := p.common.retainedCal_absorb_sqrt (K := A.Kl * (3 + A.Kl)) (θ := A.θ)
    (m := A.ml + A.COmega) A.θ_pos
    (by have := p.common.retainedCal_CL2_ge A hc; omega)
    (p.common.retainedCal_K_main_θ A hc hK)
  have h1 : p.retainedCalOmega A.COmega h + A.Kl * p.epsilon h ≤
      (3 + A.Kl) * p.common.L1 ^ A.COmega * T0 := by
    have : A.Kl * p.epsilon h ≤ A.Kl * T0 := mul_le_mul_of_nonneg_left hε (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hpowC hT0nn]
  have hKnn : 0 ≤ A.Kl * p.common.L1 ^ A.ml := by
    have := p.common.retainedCal_one_le_loss A; linarith
  calc A.Kl * p.common.L1 ^ A.ml * (p.retainedCalOmega A.COmega h + A.Kl * p.epsilon h)
      ≤ A.Kl * p.common.L1 ^ A.ml * ((3 + A.Kl) * p.common.L1 ^ A.COmega * T0) :=
        mul_le_mul_of_nonneg_left h1 hKnn
    _ = (A.Kl * (3 + A.Kl) * p.common.L1 ^ (A.ml + A.COmega)) * T0 := by ring
    _ ≤ (A.θ * Real.sqrt p.common.L2) * T0 := mul_le_mul_of_nonneg_right habs hT0nn
    _ = A.θ * Real.sqrt p.common.d2 := by
        rw [hT0]; field_simp

/-- `η h 𝔏₁ 𝔡₂ ≪ 1` (`η h p R² ≤ c` of `prop:guiding-trajectory`, `p = 𝔏₁`, `R² = 𝔡₂`). -/
theorem retainedCal_loss_eta_h_L1_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.eta * h * p.common.L1 * p.common.d2) ≤ A.θ := by
  have hX := p.retainedCal_eta_mul_h_mul_d2_le hhi
  have := p.common.retainedCal_absorb (X := p.eta * h * p.common.d2) (K := A.Kl) (θ := A.θ)
    (e := 7) (m := A.ml + 1) (by have := p.eta_pos; have := p.common.d2_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  calc A.Kl * p.common.L1 ^ A.ml * (p.eta * h * p.common.L1 * p.common.d2)
      = A.Kl * p.common.L1 ^ (A.ml + 1) * (p.eta * h * p.common.d2) := by ring
    _ ≤ A.θ := this

/-- **`η Ω_h ≤ 3 𝔏₁^{C_Ω} ε_h/𝔏₂`** on every interval (the exact relations behind
`eq:coarse-guiding-margin` and `eq:fine-guiding-margin`). -/
theorem retainedCal_eta_mul_Omega_le (p : ReferenceSchedule c data) (COmega : ℕ) {h : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC) :
    p.eta * p.retainedCalOmega COmega h ≤
      3 * p.common.L1 ^ COmega * (p.epsilon h / p.common.L2) := by
  have hL := p.common.one_lt_L2
  have hL0 := p.common.L2_pos
  have hd := p.common.d2_pos
  have hη0 := p.eta_pos
  have hη1 := p.retainedCal_eta_le_inv_L2
  have hη : p.eta ≤ 1 := hη1.trans ((div_le_one hL0).2 hL.le)
  have hε := p.epsilon_pos h
  have hεL : 0 ≤ p.epsilon h / p.common.L2 := by positivity
  have hE := p.retainedCal_E_le h
  have hE0 := p.retainedCal_E_nonneg h
  have hL1pow : 0 ≤ p.common.L1 ^ COmega := (pow_pos p.common.L1_pos _).le
  have hηE : p.eta * p.retainedCalE h ≤ p.epsilon h / p.common.L2 := by
    calc p.eta * p.retainedCalE h ≤ 1 * p.retainedCalE h :=
          mul_le_mul_of_nonneg_right hη hE0
      _ ≤ _ := by linarith
  unfold retainedCalOmega
  split_ifs with hf
  · have ht := p.tolerance_pos h
    have ht1 := p.retainedCal_one_le_tolerance hhi
    have hε2 := p.epsilon_sq h
    have a1 : p.eta * Real.sqrt (p.tolerance h / p.common.L2) ≤ p.epsilon h / p.common.L2 := by
      apply le_of_sq_le_sq _ hεL
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, hε2]
      have : p.eta ^ 2 * (p.tolerance h / p.common.L2) ≤
          p.eta * (1 / p.common.L2) * (p.tolerance h / p.common.L2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      calc p.eta ^ 2 * (p.tolerance h / p.common.L2)
          ≤ p.eta * (1 / p.common.L2) * (p.tolerance h / p.common.L2) := this
        _ = p.eta * p.tolerance h / p.common.L2 ^ 2 := by field_simp
    have a2 : p.eta * (h * Real.sqrt p.common.d2) ≤ p.epsilon h / p.common.L2 := by
      apply le_of_sq_le_sq _ hεL
      rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, div_pow, hε2]
      have h2 := p.retainedCal_h_sq_mul_d2_le hh.le hhi
      have hL13 : 1 / p.common.L2 ^ 13 ≤ 1 / p.common.L2 := by
        exact one_div_le_one_div_of_le hL0 (by
          calc p.common.L2 = p.common.L2 ^ 1 := (pow_one _).symm
            _ ≤ p.common.L2 ^ 13 := pow_le_pow_right₀ hL.le (by decide))
      have h3 : p.eta ^ 2 * (h ^ 2 * p.common.d2) ≤ p.eta * (1 / p.common.L2) * (1 / p.common.L2) := by
        apply mul_le_mul _ (h2.trans hL13) (by positivity) (by positivity)
        calc p.eta ^ 2 = p.eta * p.eta := sq _
          _ ≤ p.eta * (1 / p.common.L2) := mul_le_mul_of_nonneg_left hη1 hη0.le
      calc p.eta ^ 2 * (h ^ 2 * p.common.d2)
          ≤ p.eta * (1 / p.common.L2) * (1 / p.common.L2) := h3
        _ = p.eta * 1 / p.common.L2 ^ 2 := by field_simp
        _ ≤ p.eta * p.tolerance h / p.common.L2 ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
    calc p.eta * (p.common.L1 ^ COmega * (Real.sqrt (p.tolerance h / p.common.L2) +
          h * Real.sqrt p.common.d2 + p.retainedCalE h))
        = p.common.L1 ^ COmega * (p.eta * Real.sqrt (p.tolerance h / p.common.L2) +
          p.eta * (h * Real.sqrt p.common.d2) + p.eta * p.retainedCalE h) := by ring
      _ ≤ p.common.L1 ^ COmega * (3 * (p.epsilon h / p.common.L2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL1pow
      _ = _ := by ring
  · have hf' : h ≤ p.hF := not_lt.1 hf
    have hε2 := p.retainedCal_fine_epsilon_sq hf'
    have a3 : p.eta * (p.hF * (p.common.d2 * Real.sqrt p.common.d2)) ≤ p.epsilon h / p.common.L2 := by
      apply le_of_sq_le_sq _ hεL
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, div_pow, hε2]
      have e : p.eta ^ 2 * (p.hF ^ 2 * (p.common.d2 ^ 2 * p.common.d2)) =
          p.eta ^ 2 * (p.hF * p.common.d2) ^ 2 * p.common.d2 := by ring
      rw [e, p.retainedCal_hF_mul_d2]
      have hL8 : 1 ≤ p.common.L2 ^ 6 := one_le_pow₀ hL.le
      have : p.eta ^ 2 * (1 / p.common.L2 ^ 4) ^ 2 * p.common.d2 =
          p.eta * (p.eta / p.common.L2 ^ 6) * p.common.d2 / p.common.L2 ^ 2 := by
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : p.eta / p.common.L2 ^ 6 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      calc p.eta * (p.eta / p.common.L2 ^ 6) * p.common.d2 ≤ p.eta * 1 * p.common.d2 := by
            apply mul_le_mul_of_nonneg_right _ hd.le
            exact mul_le_mul_of_nonneg_left this hη0.le
        _ = _ := by ring
    calc p.eta * (p.common.L1 ^ COmega * (p.hF * (p.common.d2 * Real.sqrt p.common.d2) +
          p.retainedCalE h))
        = p.common.L1 ^ COmega * (p.eta * (p.hF * (p.common.d2 * Real.sqrt p.common.d2)) +
          p.eta * p.retainedCalE h) := by ring
      _ ≤ p.common.L1 ^ COmega * (3 * (p.epsilon h / p.common.L2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL1pow
      _ = _ := by ring

/-- **`η Ω_h ≪_log ε_h`** (`eq:coarse-guiding-margin`, `eq:fine-guiding-margin`; also the
hypothesis `η J⁴ Ω_h ≪ ε_h` of `lem:guide-without-lag` once `J⁴ ≤ 16 C₀⁴ 𝔏₁⁴` is added to the
loss): `Kl 𝔏₁^ml · η Ω_h ≤ θ ε_h`. -/
theorem retainedCal_loss_eta_mul_Omega (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Kl * p.common.L1 ^ A.ml * (p.eta * p.retainedCalOmega A.COmega h) ≤ A.θ * p.epsilon h := by
  have h1 := p.retainedCal_eta_mul_Omega_le A.COmega hh hhi
  have hε := p.epsilon_pos h
  have hK : 3 * A.Kl ≤ 16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have h1 : 1 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have := A.one_le_Kl
    have : 0 ≤ A.Kl ^ 2 + 1 := by positivity
    nlinarith [sq_nonneg (A.Kl - 1)]
  have habs := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := 3 * A.Kl) (θ := A.θ)
    (e := 1) (m := A.ml + A.COmega) (by have := p.common.L2_pos; positivity) (by simp)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_K_main_θ A hc hK)
  have hKnn : 0 ≤ A.Kl * p.common.L1 ^ A.ml := by
    have := p.common.retainedCal_one_le_loss A; linarith
  calc A.Kl * p.common.L1 ^ A.ml * (p.eta * p.retainedCalOmega A.COmega h)
      ≤ A.Kl * p.common.L1 ^ A.ml * (3 * p.common.L1 ^ A.COmega * (p.epsilon h / p.common.L2)) :=
        mul_le_mul_of_nonneg_left h1 hKnn
    _ = p.epsilon h * (3 * A.Kl * p.common.L1 ^ (A.ml + A.COmega) * (1 / p.common.L2)) := by
        rw [pow_add]; ring
    _ ≤ p.epsilon h * A.θ := mul_le_mul_of_nonneg_left habs hε.le
    _ = _ := by ring

/-! ### The clipping radius -/

/-- **`R_h² h/η ≪ 1`** (Appendix `app:parameters`, "Reverse SDE step"; the second requirement on
`R_h` of Section 4.2): `R_h² h/η ≤ θ/𝔏₂`. -/
theorem retainedCal_clip_sq_mul_le (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    p.clipRadius h ^ 2 * h / p.eta ≤ A.θ / p.common.L2 := by
  have h1 := p.retainedCal_clipRadius_sq_mul_le hh
  have hL := p.common.one_lt_L2
  have hL0 := p.common.L2_pos
  have hL1 := p.common.one_lt_L1
  have hL12 : p.common.L1 ≤ p.common.L2 := by
    simpa only [pow_one, Common.L2] using
      pow_le_pow_right₀ hL1.le p.common.constants.one_le_CL2
  have hL4 : 1 / p.common.L2 ^ 4 + p.common.L1 / p.common.L2 ^ 8 ≤ 2 * (1 / p.common.L2 ^ 4) := by
    have : p.common.L1 / p.common.L2 ^ 8 ≤ 1 / p.common.L2 ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : p.common.L2 ≤ p.common.L2 ^ 4 := by
        calc p.common.L2 = p.common.L2 ^ 1 := (pow_one _).symm
          _ ≤ p.common.L2 ^ 4 := pow_le_pow_right₀ hL.le (by decide)
      nlinarith [pow_pos hL0 4]
    linarith
  have hK : 4 * c.Cclip ^ 2 ≤ retainedKmaster c A := by
    unfold retainedKmaster
    have := A.one_le_Kl
    have h0 := c.one_le_C0
    have : 0 ≤ 16 * (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 := by positivity
    have : 0 ≤ 2 * A.Kest * A.Cest * c.C0 := by
      have := A.Kest_nonneg; have := A.Cest_pos; positivity
    linarith
  have habs := p.common.retainedCal_absorb_pow (X := 1 / p.common.L2 ^ 4) (K := 4 * c.Cclip ^ 2)
    (θ := A.θ) (e := 3) (e' := 1) (m := 0) (by positivity) le_rfl
    (by have := p.common.constants.one_le_CL2; omega) A.θ_pos
    (p.common.retainedCal_K_le_θ A hc hK)
  rw [pow_one, pow_zero, mul_one] at habs
  calc p.clipRadius h ^ 2 * h / p.eta
      ≤ 2 * c.Cclip ^ 2 * (1 / p.common.L2 ^ 4 + p.common.L1 / p.common.L2 ^ 8) := h1
    _ ≤ 2 * c.Cclip ^ 2 * (2 * (1 / p.common.L2 ^ 4)) :=
        mul_le_mul_of_nonneg_left hL4 (by positivity)
    _ = 4 * c.Cclip ^ 2 * (1 / p.common.L2 ^ 4) := by ring
    _ ≤ _ := habs

/-- **Lower bound of `R_h`** (`prop:guiding-trajectory`(ii): `R_h ≥ C[ε_res + ηΩ + √(ηhp) L]` with
`ε_res = C_e ε_h`, `p = 𝔏₁`, `L = max{1, C_ℓ L_h} = C_ℓ L_h`): for every `C_prop, C_e ≥ 0` and
`C_ℓ ≥ 1` with `C_prop (C_e + 1 + C_ℓ) ≤ C_clip` (this is the manuscript's "`C_clip` large"; it is
chosen after `C_{𝔏₂}` and before `C_{𝔏₁}`, and `retainedKmaster` depends on it),
`C_prop (C_e ε_h + η Ω_h + √(η h 𝔏₁)(C_ℓ L_h)) ≤ R_h`. -/
theorem retainedCal_clipRadius_lower (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {Cprop Ce Cl : ℝ} (hCp : 0 ≤ Cprop) (hCe : 0 ≤ Ce)
    (hCl : 1 ≤ Cl) (hclip : Cprop * (Ce + 1 + Cl) ≤ c.Cclip) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    Cprop * (Ce * p.epsilon h + p.eta * p.retainedCalOmega A.COmega h +
        Real.sqrt (p.eta * h * p.common.L1) * (Cl * p.tolerance h)) ≤ p.clipRadius h := by
  have hε := p.epsilon_pos h
  have ht := p.tolerance_pos h
  have hs := Real.sqrt_nonneg (p.eta * h * p.common.L1)
  have hηΩ : p.eta * p.retainedCalOmega A.COmega h ≤ p.epsilon h := by
    have h1 := p.retainedCal_loss_eta_mul_Omega A hc hh hhi
    have h2 := p.common.retainedCal_one_le_loss A
    have h3 : 0 ≤ p.eta * p.retainedCalOmega A.COmega h := by
      have := p.eta_pos; have := p.retainedCal_Omega_nonneg A.COmega h; positivity
    have h4 : p.eta * p.retainedCalOmega A.COmega h ≤
        A.Kl * p.common.L1 ^ A.ml * (p.eta * p.retainedCalOmega A.COmega h) := by nlinarith
    have := A.θ_le_one
    nlinarith
  have hR : p.clipRadius h = c.Cclip * (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) *
      p.tolerance h) := rfl
  rw [hR]
  have hnn : 0 ≤ p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h := by positivity
  calc Cprop * (Ce * p.epsilon h + p.eta * p.retainedCalOmega A.COmega h +
        Real.sqrt (p.eta * h * p.common.L1) * (Cl * p.tolerance h))
      ≤ Cprop * (Ce * p.epsilon h + p.epsilon h +
        Cl * (Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h)) := by
        apply mul_le_mul_of_nonneg_left _ hCp
        nlinarith
    _ ≤ Cprop * (Ce + 1 + Cl) * (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h) := by
        have h5 : 0 ≤ Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h := by positivity
        have : Ce * p.epsilon h + p.epsilon h + Cl * (Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h) ≤
            (Ce + 1 + Cl) * (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h) := by
          nlinarith
        calc Cprop * (Ce * p.epsilon h + p.epsilon h +
            Cl * (Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h))
            ≤ Cprop * ((Ce + 1 + Cl) * (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h)) :=
              mul_le_mul_of_nonneg_left this hCp
          _ = _ := by ring
    _ ≤ c.Cclip * (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h) :=
        mul_le_mul_of_nonneg_right hclip hnn

/-! ### Fine intervals (`h ≤ h_f`) -/

/-- `√a_h 𝔡₂ ≪_log E_h` on fine intervals (`√a_h 𝔡₂ = E_h/𝔏₂`). -/
theorem retainedCal_loss_fine_sqrt_precision_d2 (p : ReferenceSchedule c data)
    (A : RetainedAnalysis) (hc : RetainedCalibration c A) {h : ℝ} (hf : h ≤ p.hF) :
    A.Kl * p.common.L1 ^ A.ml * (Real.sqrt (p.precision h) * p.common.d2) ≤
      A.θ * p.retainedCalE h := by
  rw [p.retainedCal_fine_sqrt_precision_mul_d2 hf]
  have := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := A.Kl) (θ := A.θ) (e := 1)
    (m := A.ml) (by have := p.common.L2_pos; positivity) (by simp)
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  have hE := p.retainedCal_E_nonneg h
  calc A.Kl * p.common.L1 ^ A.ml * (p.retainedCalE h / p.common.L2)
      = p.retainedCalE h * (A.Kl * p.common.L1 ^ A.ml * (1 / p.common.L2)) := by ring
    _ ≤ p.retainedCalE h * A.θ := mul_le_mul_of_nonneg_left this hE
    _ = _ := by ring

/-- `h_f 𝔡₂ = 𝔏₂⁻⁴ ≪_log 1`. -/
theorem retainedCal_loss_fine_hF_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) :
    A.Kl * p.common.L1 ^ A.ml * (p.hF * p.common.d2) ≤ A.θ / p.common.L2 ^ 3 := by
  have hX : p.hF * p.common.d2 ≤ 1 / p.common.L2 ^ (3 + 1) := by
    rw [p.retainedCal_hF_mul_d2]
  exact p.common.retainedCal_absorb_pow (X := p.hF * p.common.d2) (K := A.Kl) (θ := A.θ) (e := 1)
    (e' := 3) (m := A.ml) (by have := p.hF_pos; have := p.common.d2_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)

/-- `h_f 𝔡₁ = 𝔏₂⁻⁵ ≪_log 1` (fine intervals lie in the time radius of `lem:local-posterior`). -/
theorem retainedCal_loss_fine_hF_d1 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) :
    A.Kl * p.common.L1 ^ A.ml * (p.hF * p.common.d1) ≤ A.θ / p.common.L2 ^ 4 := by
  have hX : p.hF * p.common.d1 ≤ 1 / p.common.L2 ^ (4 + 1) := by
    rw [p.retainedCal_hF_mul_d1]
  exact p.common.retainedCal_absorb_pow (X := p.hF * p.common.d1) (K := A.Kl) (θ := A.θ) (e := 1)
    (e' := 4) (m := A.ml) (by have := p.hF_pos; have := p.common.d1_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)

/-- `h_f² 𝔡₂^{3/2} √𝔡₁ ≪_log 1` (`≤ 𝔏₂⁻⁸`). -/
theorem retainedCal_loss_fine_hF_sq_d2_pow (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) :
    A.Kl * p.common.L1 ^ A.ml *
        (p.hF ^ 2 * (p.common.d2 * Real.sqrt p.common.d2) * Real.sqrt p.common.d1) ≤
      A.θ / p.common.L2 ^ 7 := by
  have hX := p.retainedCal_fine_hF_sq_d2_pow_le
  have hX' : p.hF ^ 2 * (p.common.d2 * Real.sqrt p.common.d2) * Real.sqrt p.common.d1 ≤
      1 / p.common.L2 ^ (7 + 1) := hX
  exact p.common.retainedCal_absorb_pow (e := 1) (e' := 7) (m := A.ml) (K := A.Kl) (θ := A.θ)
    (X := p.hF ^ 2 * (p.common.d2 * Real.sqrt p.common.d2) * Real.sqrt p.common.d1)
    (by have := p.hF_pos; have := p.common.d2_pos; have := p.common.d1_pos; positivity) hX'
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)

/-- `h_f E_h √𝔡₂ ≪_log √η` (the exact bound is `√η/𝔏₂⁵`). -/
theorem retainedCal_loss_fine_hF_E_sqrt_d2 (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hf : h ≤ p.hF) :
    A.Kl * p.common.L1 ^ A.ml * (p.hF * p.retainedCalE h * Real.sqrt p.common.d2) ≤
      A.θ * (Real.sqrt p.eta / p.common.L2 ^ 4) := by
  have hX := p.retainedCal_fine_hF_E_sqrt_d2_le hf
  have hη := Real.sqrt_nonneg p.eta
  have h1 := p.common.retainedCal_absorb_pow (X := 1 / p.common.L2 ^ 5) (K := A.Kl) (θ := A.θ)
    (e := 1) (e' := 4) (m := A.ml) (by have := p.common.L2_pos; positivity) le_rfl
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_Kl_le_θ A hc)
  have hK : 0 ≤ A.Kl * p.common.L1 ^ A.ml := by
    have := p.common.retainedCal_one_le_loss A; linarith
  calc A.Kl * p.common.L1 ^ A.ml * (p.hF * p.retainedCalE h * Real.sqrt p.common.d2)
      ≤ A.Kl * p.common.L1 ^ A.ml * (Real.sqrt p.eta / p.common.L2 ^ 5) :=
        mul_le_mul_of_nonneg_left hX hK
    _ = Real.sqrt p.eta * (A.Kl * p.common.L1 ^ A.ml * (1 / p.common.L2 ^ 5)) := by ring
    _ ≤ Real.sqrt p.eta * (A.θ / p.common.L2 ^ 4) := mul_le_mul_of_nonneg_left h1 hη
    _ = _ := by ring

/-! ### Picard contraction (`lem:picard-contraction`(b)): `κ_Pic ≤ 1/4` -/

theorem _root_.SqrtDiffusion.Parameters.Common.retainedCal_six_add_two_log_J_le (p : Common) :
    6 + 2 * Real.log (p.J : ℝ) ≤ 16 * (p.constants.C0 * p.L1) := by
  have hJ1 := p.retainedCal_one_le_J
  have hJ := p.retainedCal_J_le
  have hlog : Real.log (p.J : ℝ) ≤ p.J := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < p.J by linarith)
    linarith
  nlinarith

/-- **`κ_Pic ≤ 1/4` for `ρ = ρ_J`**: with `κ_Pic = C 𝔏₁^C h L_h log(J+1)` (the explicit
Lebesgue factor `6 + 2 log J ≥ log(J+1)` of `Predictor/PicardContractionLog.lean` and the generic loss
`Kl 𝔏₁^ml`), `(6 + 2 log J) Kl 𝔏₁^ml (h L_h) ≤ θ/𝔏₂ ≤ 1/4`. -/
theorem retainedCal_kappa_log_le (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    (6 + 2 * Real.log (p.common.J : ℝ)) * (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h)) ≤
      A.θ / p.common.L2 := by
  have hX := p.step_mul_tolerance_le hh
  have hK : 16 * (p.common.constants.C0 * A.Kl) ≤
      16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have := A.one_le_Kl
    have h1 : p.common.constants.C0 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have h2 : A.Kl ≤ A.Kl ^ 2 + 1 := by nlinarith [sq_nonneg (A.Kl - 1)]
    have := mul_le_mul h2 h1 (by linarith) (by positivity)
    nlinarith
  have habs := p.common.retainedCal_absorb_pow (X := h * p.tolerance h)
    (K := 16 * (p.common.constants.C0 * A.Kl)) (θ := A.θ) (e := 3) (e' := 1) (m := A.ml + 1)
    (mul_nonneg hh.le (p.tolerance_pos h).le) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_K_main_θ A hc hK)
  rw [pow_one] at habs
  have hnn : 0 ≤ A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h) := by
    have := p.common.retainedCal_one_le_loss A
    have := mul_nonneg hh.le (p.tolerance_pos h).le
    positivity
  calc (6 + 2 * Real.log (p.common.J : ℝ)) * (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h))
      ≤ (16 * (p.common.constants.C0 * p.common.L1)) *
        (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h)) :=
        mul_le_mul_of_nonneg_right p.common.retainedCal_six_add_two_log_J_le hnn
    _ = 16 * (p.common.constants.C0 * A.Kl) * p.common.L1 ^ (A.ml + 1) * (h * p.tolerance h) := by
        ring
    _ ≤ _ := habs

theorem retainedCal_kappa_log_le_quarter (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    (6 + 2 * Real.log (p.common.J : ℝ)) * (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h)) ≤
      1 / 4 := by
  refine (p.retainedCal_kappa_log_le A hc hh).trans ?_
  have hL := p.common.one_lt_L2
  have := A.θ_le_quarter
  have := A.θ_pos
  rw [div_le_iff₀ p.common.L2_pos]
  nlinarith

/-- **`κ_Pic ≤ 1/4` for `ρ = ρ_*`, coarse and general intervals**: factor `J²`,
`Kl 𝔏₁^ml J² (h L_h) ≤ θ/𝔏₂ ≤ 1/4`. -/
theorem retainedCal_kappa_J_sq_le (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.tolerance h) ≤
      A.θ / p.common.L2 := by
  have hX := p.step_mul_tolerance_le hh
  have hJ := p.common.retainedCal_J_le
  have hJ0 : (0 : ℝ) ≤ p.common.J := Nat.cast_nonneg _
  have hK : 4 * (A.Kl * p.common.constants.C0 ^ 2) ≤
      16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have := A.one_le_Kl
    have h1 : p.common.constants.C0 ^ 2 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have h2 : A.Kl ≤ A.Kl ^ 2 + 1 := by nlinarith [sq_nonneg (A.Kl - 1)]
    have := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith
  have habs := p.common.retainedCal_absorb_pow (X := h * p.tolerance h)
    (K := 4 * (A.Kl * p.common.constants.C0 ^ 2)) (θ := A.θ) (e := 3) (e' := 1) (m := A.ml + 2)
    (mul_nonneg hh.le (p.tolerance_pos h).le) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_K_main_θ A hc hK)
  rw [pow_one] at habs
  have hJ2 : (p.common.J : ℝ) ^ 2 ≤ 4 * p.common.constants.C0 ^ 2 * p.common.L1 ^ 2 := by
    have := pow_le_pow_left₀ hJ0 hJ 2
    nlinarith
  have hnn : 0 ≤ A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h) := by
    have := p.common.retainedCal_one_le_loss A
    have := mul_nonneg hh.le (p.tolerance_pos h).le
    positivity
  calc A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.tolerance h)
      = (p.common.J : ℝ) ^ 2 * (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h)) := by ring
    _ ≤ (4 * p.common.constants.C0 ^ 2 * p.common.L1 ^ 2) *
        (A.Kl * p.common.L1 ^ A.ml * (h * p.tolerance h)) := mul_le_mul_of_nonneg_right hJ2 hnn
    _ = 4 * (A.Kl * p.common.constants.C0 ^ 2) * p.common.L1 ^ (A.ml + 2) * (h * p.tolerance h) := by
        ring
    _ ≤ _ := habs

theorem retainedCal_kappa_J_sq_le_quarter (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.tolerance h) ≤ 1 / 4 := by
  refine (p.retainedCal_kappa_J_sq_le A hc hh).trans ?_
  have hL := p.common.one_lt_L2
  have := A.θ_le_quarter
  have := A.θ_pos
  rw [div_le_iff₀ p.common.L2_pos]
  nlinarith

/-- **`κ_Pic ≤ 1/4` on fine intervals** (`ρ = ρ_*`, `lem:fine-residual`): the contraction factor
`C 𝔏₁^C h_f 𝔡₁ J² < 1/4`, `Kl 𝔏₁^ml J² (h 𝔡₁) ≤ θ/𝔏₂⁴ ≤ 1/4` for `0 < h ≤ h_f`. -/
theorem retainedCal_kappa_fine_le (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hf : h ≤ p.hF) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.common.d1) ≤
      A.θ / p.common.L2 ^ 4 := by
  have hX : h * p.common.d1 ≤ 1 / p.common.L2 ^ (4 + 1) := by
    rw [← p.retainedCal_hF_mul_d1]
    exact mul_le_mul_of_nonneg_right hf p.common.d1_pos.le
  have hJ := p.common.retainedCal_J_le
  have hJ0 : (0 : ℝ) ≤ p.common.J := Nat.cast_nonneg _
  have hK : 4 * (A.Kl * p.common.constants.C0 ^ 2) ≤
      16 * (A.Kl ^ 2 + 1) * (p.common.constants.C0 + 1) ^ 2 := by
    have h0 := p.common.constants.one_le_C0
    have := A.one_le_Kl
    have h1 : p.common.constants.C0 ^ 2 ≤ (p.common.constants.C0 + 1) ^ 2 := by nlinarith
    have h2 : A.Kl ≤ A.Kl ^ 2 + 1 := by nlinarith [sq_nonneg (A.Kl - 1)]
    have := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith
  have habs := p.common.retainedCal_absorb_pow (X := h * p.common.d1)
    (K := 4 * (A.Kl * p.common.constants.C0 ^ 2)) (θ := A.θ) (e := 1) (e' := 4) (m := A.ml + 2)
    (by have := p.common.d1_pos; positivity) hX
    (by have := p.common.retainedCal_CL2_ge A hc; omega) A.θ_pos
    (p.common.retainedCal_K_main_θ A hc hK)
  have hJ2 : (p.common.J : ℝ) ^ 2 ≤ 4 * p.common.constants.C0 ^ 2 * p.common.L1 ^ 2 := by
    have := pow_le_pow_left₀ hJ0 hJ 2
    nlinarith
  have hnn : 0 ≤ A.Kl * p.common.L1 ^ A.ml * (h * p.common.d1) := by
    have := p.common.retainedCal_one_le_loss A
    have := p.common.d1_pos
    positivity
  calc A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.common.d1)
      = (p.common.J : ℝ) ^ 2 * (A.Kl * p.common.L1 ^ A.ml * (h * p.common.d1)) := by ring
    _ ≤ (4 * p.common.constants.C0 ^ 2 * p.common.L1 ^ 2) *
        (A.Kl * p.common.L1 ^ A.ml * (h * p.common.d1)) := mul_le_mul_of_nonneg_right hJ2 hnn
    _ = 4 * (A.Kl * p.common.constants.C0 ^ 2) * p.common.L1 ^ (A.ml + 2) * (h * p.common.d1) := by
        ring
    _ ≤ _ := habs

theorem retainedCal_kappa_fine_le_quarter (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hf : h ≤ p.hF) :
    A.Kl * p.common.L1 ^ A.ml * (p.common.J : ℝ) ^ 2 * (h * p.common.d1) ≤ 1 / 4 := by
  refine (p.retainedCal_kappa_fine_le A hc hh hf).trans ?_
  have hL := p.common.one_lt_L2
  have hL4 : 1 ≤ p.common.L2 ^ 4 := one_le_pow₀ hL.le
  have := A.θ_le_quarter
  have := A.θ_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The score coefficient `B = C_B √(𝔡*/n₀) 𝔏₀^𝖻` -/

/-- `1/η = 𝔡₂/(n₀ + 𝔏₁) ≤ 𝔏₂ 𝔡*/n₀`. -/
theorem retainedCal_inv_eta_le (p : ReferenceSchedule c data) :
    1 / p.eta ≤ p.common.L2 * (data.dstar / p.n0) := by
  have hn := p.n0_pos
  have hL1 := p.common.L1_pos
  have hL2 := p.common.L2_pos
  have hn1 : p.n0 ≤ data.dstar := p.n0_le_dstar
  have hds : (1 : ℝ) ≤ data.dstar / p.n0 := by rw [le_div_iff₀ hn]; linarith
  have hη : p.eta = (p.n0 + p.common.L1) / (p.common.L2 * p.common.d1) := rfl
  rw [hη, one_div_div, div_le_iff₀ (by linarith)]
  have h1 : data.dstar + p.common.L1 ≤ data.dstar / p.n0 * (p.n0 + p.common.L1) := by
    have : data.dstar / p.n0 * p.n0 = data.dstar := by field_simp
    nlinarith
  change p.common.L2 * (data.dstar + p.common.L1) ≤ _
  calc p.common.L2 * (data.dstar + p.common.L1)
      ≤ p.common.L2 * (data.dstar / p.n0 * (p.n0 + p.common.L1)) :=
        mul_le_mul_of_nonneg_left h1 hL2.le
    _ = _ := by ring

/-- **The `B²` margin** (Appendix `app:parameters`, last paragraph of "Order of constants"): for the
moment-count exponent `C` of `𝔏₂^C/η ≤ B²` (proof of `prop:accuracy-event-transfer`), the exponent
`𝖻` and the constant `C_B` of `B = C_B √(𝔡*/n₀) 𝔏₀^𝖻` can be chosen last: whenever
`C_{𝔏₂}(C+1) ≤ 2𝖻` and `C_{𝔏₁}^{C_{𝔏₂}(C+1)} ≤ C_B²`, `𝔏₂^C/η ≤ B²`. -/
theorem retainedCal_B_sq_margin (p : ReferenceSchedule c data) (C b : ℕ) (CB : ℝ)
    (hb : c.CL2 * (C + 1) ≤ 2 * b) (hCB : c.CL1 ^ (c.CL2 * (C + 1)) ≤ CB ^ 2) :
    p.common.L2 ^ C / p.eta ≤ (CB * Real.sqrt (data.dstar / p.n0) * p.common.L0 ^ b) ^ 2 := by
  have hn := p.n0_pos
  have hL2 := p.common.L2_pos
  have hη := p.eta_pos
  have hL0 := p.common.one_lt_L0
  have hds : 0 ≤ data.dstar / p.n0 := by
    have := p.common.problem.one_le_dstar
    positivity
  have h1 : p.common.L2 ^ C / p.eta ≤ p.common.L2 ^ (C + 1) * (data.dstar / p.n0) := by
    calc p.common.L2 ^ C / p.eta = p.common.L2 ^ C * (1 / p.eta) := by ring
      _ ≤ p.common.L2 ^ C * (p.common.L2 * (data.dstar / p.n0)) :=
          mul_le_mul_of_nonneg_left p.retainedCal_inv_eta_le (by positivity)
      _ = _ := by ring
  have h2 : p.common.L2 ^ (C + 1) ≤ CB ^ 2 * p.common.L0 ^ (2 * b) := by
    have e : p.common.L2 ^ (C + 1) = c.CL1 ^ (c.CL2 * (C + 1)) * p.common.L0 ^ (c.CL2 * (C + 1)) := by
      rw [Common.L2, ← pow_mul, Common.L1, mul_pow]; rfl
    rw [e]
    apply mul_le_mul hCB (pow_le_pow_right₀ hL0.le hb) (by positivity) (by positivity)
  have e2 : (CB * Real.sqrt (data.dstar / p.n0) * p.common.L0 ^ b) ^ 2 =
      CB ^ 2 * p.common.L0 ^ (2 * b) * (data.dstar / p.n0) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hds, ← pow_mul, mul_comm b 2]; ring
  rw [e2]
  calc p.common.L2 ^ C / p.eta ≤ p.common.L2 ^ (C + 1) * (data.dstar / p.n0) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hds

end ReferenceSchedule
end SqrtDiffusion.Parameters
